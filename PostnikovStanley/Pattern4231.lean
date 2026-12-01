module

public import Mathlib.Data.Finset.Sort
public import PostnikovStanley.FrozenEmbedding

/-!
# All-`n` Non-SCNP Theorems for `4231`- and `1324`-Containing Permutations

This file proves the "if" directions of the two halves of Conjecture 6.2 (labelled (a) and (b)
in Shah's Conjecture 1.1; numbered Conjecture 5.2 in `arXiv:2411.16654v1`) of An–Tung–Zhang
(*Algebraic Combinatorics* 8(6), pp. 1459–1472, `doi:10.5802/alco.450`, `arXiv:2411.16654`), also
highlighted in Shah (`arXiv:2611.37903v1`, Conjecture 1.1 & Open Problem 1, where it was verified
computationally only for `n ≤ 10`):

- **`exists_not_hasSCNP_of_contains_4231`** (and `exists_not_hasSupportSCNP_of_contains_4231`):
  For every `n : ℕ` and every permutation `w : Equiv.Perm (Fin n)` containing the pattern `4231`,
  there exists `u : Equiv.Perm (Fin n)` with `BruhatLe u w` such that the Postnikov–Stanley
  polynomial `D_u^w` fails SCNP (`¬ HasSCNP u w`, hence also `¬ HasSupportSCNP u w`).
- **`exists_not_hasSCNP_of_contains_1324`** (and `exists_not_hasSupportSCNP_of_contains_1324`):
  For every `n : ℕ` and every permutation `u : Equiv.Perm (Fin n)` containing the pattern `1324`,
  there exists `w : Equiv.Perm (Fin n)` with `BruhatLe u w` such that `¬ HasSCNP u w`
  (hence also `¬ HasSupportSCNP u w`).

## Proof Overview

1. **Minimal `4231` reduction**: Given `w` containing `4231`, pick an occurrence `(i₁ < i₂ < i₃ < i₄)`
   minimizing `(i₄ - i₁, i₃ - i₂)`. Setting `u = w * swap i₁ i₄ * swap i₂ i₃`, every entry outside
   the box `R = {q | i₁ ≤ q ≤ i₄ ∧ w i₄ ≤ w q ≤ w i₁}` is frozen, so `FrozenData` reduces `[u, w]`
   to a canonical interval `[K.bottom, K.w]` (`Canonical4231 m`) in `S_m` (`m ≥ 4`).
2. **4-Cycle Barrier (`two_window_lower_bound`)**: In any `Canonical4231 m` interval
   of length `2m - 4`, rank invariance at `(p, v)` for `b < v ≤ c` forbids `S_A` from reaching
   position `m - 1`, forbids `S_B` from reaching position `0`, and forces `c` and `b` to cross
   position `p` in opposite directions, preventing all four endpoint visits simultaneously.
   This yields `2m - 5 + kA + kB ≤ windowCount 0 (m - 2) C + windowCount 1 (m - 1) C` for every
   saturated chain `C`.
3. **Witness chains (`exists_witness_CL`, `exists_witness_CR`)**: Cyclic shifting on
   `V' = {0, ..., m - 2} \ w(S_A)` produces `z† ⋖ z* → w` with `RankLe K.bottom z†` (via
   Ehresmann's criterion) and `windowCount 0 (m - 2) C_L = m - 3 + kA`. Reverse-complement
   conjugation `revConj` yields `C_R` with `windowCount 1 (m - 1) C_R = m - 3 + kB`.
4. **Two-Window Obstruction**: `(m - 3 + kA) + (m - 3 + kB) < 2m - 5 + kA + kB`, so
   `not_hasSCNP_of_two_windows` proves `¬ HasSCNP K.bottom K.w`.
5. **Mirror symmetry**: Left-multiplication by `w₀` (`hasSCNP_revLeft_iff`) immediately deduces
   the `1324` theorem from the `4231` theorem.
-/

set_option autoImplicit false

@[expose] public section

namespace PostnikovStanley

open scoped BigOperators

section CanonicalDef

/-- Canonical minimal `4231`-interval data in `S_m` (`m ≥ 4`):
`w = (m-1, A, b, c, B, 0)` with `b = w p < c = w (p + 1)`, every entry in `A` (`0 < i < p`)
strictly below `c`, and every entry in `B` (`p + 1 < j < m - 1`) strictly above `b`. -/
structure Canonical4231 (m : ℕ) where
  hm : 4 ≤ m
  w : Equiv.Perm (Fin m)
  p : Fin m
  hp_pos : 0 < p.1
  hp_lt : p.1 + 2 < m
  hw0 : w ⟨0, by omega⟩ = ⟨m - 1, by omega⟩
  hwLast : w ⟨m - 1, by omega⟩ = ⟨0, by omega⟩
  hbc : w p < w ⟨p.1 + 1, by omega⟩
  hA_lt : ∀ i : Fin m, 0 < i.1 → i.1 < p.1 → w i < w ⟨p.1 + 1, by omega⟩
  hB_gt : ∀ j : Fin m, p.1 + 1 < j.1 → j.1 < m - 1 → w p < w j

namespace Canonical4231

variable {m : ℕ} (K : Canonical4231 m)

def idx0 : Fin m := ⟨0, by have := K.hm; omega⟩
def idxLast : Fin m := ⟨m - 1, by have := K.hm; omega⟩
def idxP1 : Fin m := ⟨K.p.1 + 1, by have := K.hp_lt; omega⟩

lemma idx0_le (x : Fin m) : K.idx0 ≤ x := Nat.zero_le x.1
lemma le_idxLast (x : Fin m) : x ≤ K.idxLast := by
  have := x.2; show x.1 ≤ m - 1; omega
lemma w_idx0 : K.w K.idx0 = K.idxLast := K.hw0
lemma w_idxLast : K.w K.idxLast = K.idx0 := K.hwLast

def valB : Fin m := K.w K.p
def valC : Fin m := K.w K.idxP1

/-- The canonical lower bound `u = w * swap 0 (m - 1) * swap p (p + 1)`. -/
def bottom : Equiv.Perm (Fin m) :=
  K.w * Equiv.swap K.idx0 K.idxLast * Equiv.swap K.p K.idxP1

/-- Left middle entries `S_A = {i ∈ (0, p) | b < w i < c}` (automatically `< c` by `hA_lt`). -/
def setA : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m => 0 < i.1 ∧ i.1 < K.p.1 ∧ K.valB < K.w i

/-- Right middle entries `S_B = {j ∈ (p + 1, m - 1) | b < w j < c}` (automatically `> b` by `hB_gt`). -/
def setB : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m => K.p.1 + 1 < j.1 ∧ j.1 < m - 1 ∧ K.w j < K.valC

lemma idx0_lt_p : K.idx0 < K.p := K.hp_pos
lemma p_lt_idxP1 : K.p < K.idxP1 := by simp [idxP1, Fin.lt_def]
lemma idxP1_lt_idxLast : K.idxP1 < K.idxLast := by
  have := K.hp_lt; simp [idxP1, idxLast, Fin.lt_def]; omega
lemma idx0_lt_idxLast : K.idx0 < K.idxLast := lt_trans K.idx0_lt_p (lt_trans K.p_lt_idxP1 K.idxP1_lt_idxLast)

lemma valB_lt_valC : K.valB < K.valC := K.hbc

lemma val0_lt_valB : K.idx0 < K.valB := by
  have hne : K.valB ≠ K.idx0 := by
    intro h
    have := K.w.injective (h.trans K.w_idxLast.symm)
    have h1 : K.p.1 = m - 1 := congrArg Fin.val this
    have := K.hp_lt; omega
  exact lt_of_le_of_ne (K.idx0_le _) hne.symm

lemma valC_lt_valLast : K.valC < K.idxLast := by
  have hne : K.valC ≠ K.idxLast := by
    intro h
    have := K.w.injective (h.trans K.w_idx0.symm)
    have h1 : K.p.1 + 1 = 0 := congrArg Fin.val this
    omega
  exact lt_of_le_of_ne (K.le_idxLast _) hne

lemma bottom_idx0 : K.bottom K.idx0 = K.idx0 := by
  have h0p : K.idx0 ≠ K.p := ne_of_lt K.idx0_lt_p
  have h0p1 : K.idx0 ≠ K.idxP1 := ne_of_lt (lt_trans K.idx0_lt_p K.p_lt_idxP1)
  simp only [bottom, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h0p h0p1,
    Equiv.swap_apply_left]
  exact K.hwLast

lemma bottom_idxLast : K.bottom K.idxLast = K.idxLast := by
  have hlp : K.idxLast ≠ K.p := ne_of_gt (lt_trans K.p_lt_idxP1 K.idxP1_lt_idxLast)
  have hlp1 : K.idxLast ≠ K.idxP1 := ne_of_gt K.idxP1_lt_idxLast
  simp only [bottom, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hlp hlp1,
    Equiv.swap_apply_right]
  exact K.hw0

lemma bottom_p : K.bottom K.p = K.valC := by
  have hp10 : K.idxP1 ≠ K.idx0 := ne_of_gt (lt_trans K.idx0_lt_p K.p_lt_idxP1)
  have hp1l : K.idxP1 ≠ K.idxLast := ne_of_lt K.idxP1_lt_idxLast
  simp only [bottom, valC, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hp10 hp1l]

lemma bottom_idxP1 : K.bottom K.idxP1 = K.valB := by
  have hp0 : K.p ≠ K.idx0 := ne_of_gt K.idx0_lt_p
  have hpl : K.p ≠ K.idxLast := ne_of_lt (lt_trans K.p_lt_idxP1 K.idxP1_lt_idxLast)
  simp only [bottom, valB, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hp0 hpl]

lemma bottom_other {i : Fin m} (h0 : i ≠ K.idx0) (hL : i ≠ K.idxLast)
    (hp : i ≠ K.p) (hp1 : i ≠ K.idxP1) : K.bottom i = K.w i := by
  simp only [bottom, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hp hp1,
    Equiv.swap_apply_of_ne_of_ne h0 hL]

lemma mem_setA_lt_valC {i : Fin m} (hi : i ∈ K.setA) : K.w i < K.valC := by
  have h := (Finset.mem_filter.mp hi).2
  exact K.hA_lt i h.1 h.2.1

lemma mem_setB_gt_valB {j : Fin m} (hj : j ∈ K.setB) : K.valB < K.w j := by
  have h := (Finset.mem_filter.mp hj).2
  exact K.hB_gt j h.1 h.2.1

/-- Exact Bruhat length of `[K.bottom, K.w]` is `2m - 4`. -/
lemma invCount_w_eq_bottom_add : invCount K.w = invCount K.bottom + (2 * m - 4) := by
  let u₁ : Equiv.Perm (Fin m) := K.w * Equiv.swap K.idx0 K.idxLast
  have hcov : BruhatCoverStep u₁ K.bottom K.p K.idxP1 := by
    have hp0 : K.p ≠ K.idx0 := ne_of_gt K.idx0_lt_p
    have hpl : K.p ≠ K.idxLast := ne_of_lt (lt_trans K.p_lt_idxP1 K.idxP1_lt_idxLast)
    have hp10 : K.idxP1 ≠ K.idx0 := ne_of_gt (lt_trans K.idx0_lt_p K.p_lt_idxP1)
    have hp1l : K.idxP1 ≠ K.idxLast := ne_of_lt K.idxP1_lt_idxLast
    refine ⟨K.p_lt_idxP1, ?_, ?_, rfl⟩
    · simp only [u₁, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hp0 hpl,
        Equiv.swap_apply_of_ne_of_ne hp10 hp1l]
      exact K.hbc
    · intro c h1 h2
      have hc1 : K.p.1 < c.1 := h1
      have hc2 : c.1 < K.p.1 + 1 := h2
      omega
  have hinv_bot : invCount K.bottom = invCount u₁ + 1 := invCount_of_bruhatCoverStep hcov
  -- Compare inversions of `K.w` and `u₁`: `u₁ 0 = 0`, `u₁ (m-1) = m-1`, `w 0 = m-1`, `w (m-1) = 0`.
  have hu₁0 : u₁ K.idx0 = K.idx0 := by simp [u₁, Equiv.Perm.mul_apply, K.w_idxLast]
  have hu₁L : u₁ K.idxLast = K.idxLast := by simp [u₁, Equiv.Perm.mul_apply, K.w_idx0]
  let Sw := Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2 ∧ K.w p.2 < K.w p.1
  let Su := Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2 ∧ u₁ p.2 < u₁ p.1
  let E0 := Finset.univ.filter fun p : Fin m × Fin m => p.1 = K.idx0 ∧ K.idx0 < p.2
  let EL := Finset.univ.filter fun p : Fin m × Fin m => K.idx0 < p.1 ∧ p.1 < K.idxLast ∧ p.2 = K.idxLast
  have hSu_mid : ∀ p ∈ Su, K.idx0 < p.1 ∧ p.2 < K.idxLast := by
    intro ⟨i, j⟩ hp
    simp only [Su, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨?_, ?_⟩
    · by_contra h0
      have hi0 : i = K.idx0 := le_antisymm (not_lt.mp h0) (K.idx0_le _)
      subst hi0
      rw [hu₁0] at hp
      exact not_lt.mpr (K.idx0_le _) hp.2
    · by_contra hL
      have hjL : j = K.idxLast := le_antisymm (K.le_idxLast _) (not_lt.mp hL)
      subst hjL
      rw [hu₁L] at hp
      exact not_lt.mpr (K.le_idxLast _) hp.2
  have hSw_eq : Sw = Su ∪ (E0 ∪ EL) := by
    ext ⟨i, j⟩
    simp only [Sw, Su, E0, EL, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hij, hval⟩
      by_cases hi0 : i = K.idx0
      · right; left; exact ⟨hi0, hi0 ▸ hij⟩
      · by_cases hjL : j = K.idxLast
        · right; right
          have hi0' : K.idx0 < i := lt_of_le_of_ne (K.idx0_le _) (Ne.symm hi0)
          exact ⟨hi0', hjL ▸ hij, hjL⟩
        · left
          have hiL : i ≠ K.idxLast := fun heq => by
            have : j.1 < m := j.2
            have : i.1 < j.1 := hij
            rw [heq] at this; simp [idxLast] at this; omega
          have hj0 : j ≠ K.idx0 := fun heq => by
            have : i.1 < j.1 := hij
            rw [heq] at this; simp [idx0] at this
          refine ⟨hij, ?_⟩
          simpa [u₁, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi0 hiL,
            Equiv.swap_apply_of_ne_of_ne hj0 hjL] using hval
    · rintro (⟨hij, hval⟩ | ⟨rfl, hj⟩ | ⟨hi0, hiL, rfl⟩)
      · have hmid := hSu_mid (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hval⟩)
        have hi0 : i ≠ K.idx0 := ne_of_gt hmid.1
        have hiL : i ≠ K.idxLast := ne_of_lt (lt_trans hij hmid.2)
        have hj0 : j ≠ K.idx0 := ne_of_gt (lt_trans hmid.1 hij)
        have hjL : j ≠ K.idxLast := ne_of_lt hmid.2
        refine ⟨hij, ?_⟩
        simpa [u₁, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi0 hiL,
          Equiv.swap_apply_of_ne_of_ne hj0 hjL] using hval
      · refine ⟨hj, ?_⟩
        rw [K.w_idx0]
        have hne : K.w j ≠ K.idxLast := fun heq => (ne_of_gt hj) (K.w.injective (heq.trans K.w_idx0.symm))
        exact lt_of_le_of_ne (K.le_idxLast _) hne
      · refine ⟨hiL, ?_⟩
        rw [K.w_idxLast]
        have hne : K.w i ≠ K.idx0 := fun heq => (ne_of_lt hiL) (K.w.injective (heq.trans K.w_idxLast.symm))
        exact lt_of_le_of_ne (K.idx0_le _) hne.symm
  have hd1 : Disjoint E0 EL := by
    rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1 h2
    simp only [E0, EL, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact absurd (h1.1 ▸ h2.1) (lt_irrefl _)
  have hd2 : Disjoint Su (E0 ∪ EL) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have hmid := hSu_mid p h1
    simp only [Finset.mem_union, E0, EL, Finset.mem_filter, Finset.mem_univ, true_and] at h2
    rcases h2 with ⟨h2, _⟩ | ⟨_, _, h2⟩
    · exact (ne_of_gt hmid.1) h2
    · exact (ne_of_lt hmid.2) h2
  have hE0 : E0.card = m - 1 := by
    have hbij : E0.card = (Finset.univ.erase K.idx0).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_erase.mpr ⟨ne_of_gt hp.2, Finset.mem_univ _⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext (hp₁.1.trans hp₂.1.symm) heq
      · intro j hj
        have hne : j ≠ K.idx0 := (Finset.mem_erase.mp hj).1
        refine ⟨(K.idx0, j), ?_, rfl⟩
        simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_le_of_ne (K.idx0_le _) hne.symm
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have hEL : EL.card = m - 2 := by
    have hbij : EL.card = ((Finset.univ.erase K.idx0).erase K.idxLast).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [EL, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_erase.mpr ⟨ne_of_lt hp.2.1,
          Finset.mem_erase.mpr ⟨ne_of_gt hp.1, Finset.mem_univ _⟩⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [EL, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext heq (hp₁.2.2.trans hp₂.2.2.symm)
      · intro i hi
        have hL : i ≠ K.idxLast := (Finset.mem_erase.mp hi).1
        have h0 : i ≠ K.idx0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        refine ⟨(i, K.idxLast), ?_, rfl⟩
        simp only [EL, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨lt_of_le_of_ne (K.idx0_le _) h0.symm, lt_of_le_of_ne (K.le_idxLast _) hL, trivial⟩
    have hmemL : K.idxLast ∈ Finset.univ.erase K.idx0 :=
      Finset.mem_erase.mpr ⟨ne_of_gt K.idx0_lt_idxLast, Finset.mem_univ _⟩
    rw [hbij, Finset.card_erase_of_mem hmemL, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_fin]
    omega
  have hcard : Sw.card = Su.card + (m - 1) + (m - 2) := by
    rw [hSw_eq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hE0, hEL]
    omega
  change Sw.card = invCount K.bottom + (2 * m - 4)
  change invCount K.bottom = Su.card + 1 at hinv_bot
  have := K.hm
  omega

end Canonical4231

end CanonicalDef

section FourCycleBarrier

/-- The `t`-th permutation along a saturated chain (clamped at `w` for `t ≥ C.length`). -/
def chainAt {n : ℕ} : ∀ {u w : Equiv.Perm (Fin n)}, SaturatedChain u w → ℕ → Equiv.Perm (Fin n)
  | _, w, .nil _, _ => w
  | u, _, .cons _ _ _ _, 0 => u
  | _, _, .cons _ _ _ rest, t + 1 => chainAt rest t

lemma chainAt_zero {n : ℕ} {u w : Equiv.Perm (Fin n)} (C : SaturatedChain u w) :
    chainAt C 0 = u := by
  cases C <;> rfl

lemma chainAt_of_ge {n : ℕ} {u w : Equiv.Perm (Fin n)} (C : SaturatedChain u w) {t : ℕ}
    (ht : C.length ≤ t) : chainAt C t = w := by
  induction C generalizing t with
  | nil _ => rfl
  | cons _ _ _ rest ih =>
    cases t with
    | zero => simp [SaturatedChain.length] at ht
    | succ t =>
      simp only [SaturatedChain.length] at ht
      exact ih (by omega)

lemma rankLe_chainAt {n : ℕ} {u w : Equiv.Perm (Fin n)} (C : SaturatedChain u w) (t : ℕ) :
    RankLe u (chainAt C t) ∧ RankLe (chainAt C t) w := by
  induction C generalizing t with
  | nil _ => exact ⟨rankLe_refl _, rankLe_refl _⟩
  | cons a b h rest ih =>
    cases t with
    | zero => exact ⟨rankLe_refl _, rankLe_of_bruhatLe ⟨.cons a b h rest⟩⟩
    | succ t =>
      have ⟨h1, h2⟩ := ih t
      exact ⟨rankLe_trans (rankLe_of_bruhatCoverStep h) h1, h2⟩

lemma chainAt_step {n : ℕ} {u w : Equiv.Perm (Fin n)} (C : SaturatedChain u w) {t : ℕ}
    (ht : t < C.length) :
    ∃ a b : Fin n, BruhatCoverStep (chainAt C t) (chainAt C (t + 1)) a b := by
  induction C generalizing t with
  | nil _ => simp [SaturatedChain.length] at ht
  | cons a b h rest ih =>
    cases t with
    | zero =>
      refine ⟨a, b, ?_⟩
      simpa [chainAt, chainAt_zero] using h
    | succ t =>
      simp only [SaturatedChain.length] at ht
      exact ih (by omega)

lemma chainAt_idx0_mono {n : ℕ} (hn : 0 < n) {u w : Equiv.Perm (Fin n)} (C : SaturatedChain u w) :
    Monotone (fun t => chainAt C t ⟨0, hn⟩) := by
  refine monotone_nat_of_le_succ fun t => ?_
  by_cases ht : t < C.length
  · obtain ⟨a, b, hcov⟩ := chainAt_step C ht
    rw [hcov.2.2.2, Equiv.Perm.mul_apply]
    by_cases ha : a = ⟨0, hn⟩
    · subst ha; rw [Equiv.swap_apply_left]; exact le_of_lt hcov.2.1
    · have hb : b ≠ ⟨0, hn⟩ := fun heq => by
        have : a.1 < b.1 := hcov.1; rw [heq] at this; simp at this
      rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm hb)]
  · rw [chainAt_of_ge C (by omega), chainAt_of_ge C (by omega)]

lemma chainAt_idxLast_anti {n : ℕ} (hn : 0 < n) {u w : Equiv.Perm (Fin n)} (C : SaturatedChain u w) :
    Antitone (fun t => chainAt C t ⟨n - 1, by omega⟩) := by
  refine antitone_nat_of_succ_le fun t => ?_
  by_cases ht : t < C.length
  · obtain ⟨a, b, hcov⟩ := chainAt_step C ht
    rw [hcov.2.2.2, Equiv.Perm.mul_apply]
    by_cases hb : b = ⟨n - 1, by omega⟩
    · subst hb; rw [Equiv.swap_apply_right]; exact le_of_lt hcov.2.1
    · have ha : a ≠ ⟨n - 1, by omega⟩ := fun heq => by
        have h1 : a.1 < b.1 := hcov.1; have h2 := b.2; rw [heq] at h1; simp at h1; omega
      rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm hb)]
  · rw [chainAt_of_ge C (by omega), chainAt_of_ge C (by omega)]

lemma card_image_chainAt_idx0 {n : ℕ} (hn : 0 < n) {u w : Equiv.Perm (Fin n)}
    (C : SaturatedChain u w) :
    ((Finset.range (C.length + 1)).image (fun t => chainAt C t ⟨0, hn⟩)).card =
      C.steps.countP (fun p => decide (p.1 = ⟨0, hn⟩)) + 1 := by
  induction C with
  | nil w =>
    simp [SaturatedChain.length, SaturatedChain.steps, chainAt]
  | @cons u v w a b h rest ih =>
    have hset : (Finset.range (rest.length + 1 + 1)).image
        (fun t => chainAt (.cons a b h rest) t ⟨0, hn⟩) =
        insert (u ⟨0, hn⟩) ((Finset.range (rest.length + 1)).image
          (fun t => chainAt rest t ⟨0, hn⟩)) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨t, ht, rfl⟩
        cases t with
        | zero => left; rfl
        | succ t => right; exact ⟨t, by omega, rfl⟩
      · rintro (rfl | ⟨t, ht, rfl⟩)
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨t + 1, by omega, rfl⟩
    simp only [SaturatedChain.length, SaturatedChain.steps, List.countP_cons]
    rw [hset]
    by_cases ha : a = ⟨0, hn⟩
    · subst ha
      have hnot : u ⟨0, hn⟩ ∉ (Finset.range (rest.length + 1)).image
          (fun t => chainAt rest t ⟨0, hn⟩) := by
        simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
        intro t _ heq
        have hmono : v ⟨0, hn⟩ ≤ chainAt rest t ⟨0, hn⟩ := by
          simpa [chainAt_zero] using chainAt_idx0_mono hn rest (Nat.zero_le t)
        have hlt : u ⟨0, hn⟩ < v ⟨0, hn⟩ := by
          rw [h.2.2.2, Equiv.Perm.mul_apply, Equiv.swap_apply_left]; exact h.2.1
        rw [heq] at hmono
        exact not_lt.mpr hmono hlt
      rw [Finset.card_insert_of_notMem hnot, ih]
      simp
    · have hb : b ≠ ⟨0, hn⟩ := fun heq => by
        have : a.1 < b.1 := h.1; rw [heq] at this; simp at this
      have huv : u ⟨0, hn⟩ = v ⟨0, hn⟩ := by
        rw [h.2.2.2, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm hb)]
      have hmem : u ⟨0, hn⟩ ∈ (Finset.range (rest.length + 1)).image
          (fun t => chainAt rest t ⟨0, hn⟩) :=
        Finset.mem_image.mpr ⟨0, by simp, by rw [chainAt_zero, huv]⟩
      rw [Finset.insert_eq_of_mem hmem, ih]
      simp [ha]

lemma card_image_chainAt_idxLast {n : ℕ} (hn : 0 < n) {u w : Equiv.Perm (Fin n)}
    (C : SaturatedChain u w) :
    ((Finset.range (C.length + 1)).image (fun t => chainAt C t ⟨n - 1, by omega⟩)).card =
      C.steps.countP (fun p => decide (p.2 = ⟨n - 1, by omega⟩)) + 1 := by
  induction C with
  | nil w =>
    simp [SaturatedChain.length, SaturatedChain.steps, chainAt]
  | @cons u v w a b h rest ih =>
    have hset : (Finset.range (rest.length + 1 + 1)).image
        (fun t => chainAt (.cons a b h rest) t ⟨n - 1, by omega⟩) =
        insert (u ⟨n - 1, by omega⟩) ((Finset.range (rest.length + 1)).image
          (fun t => chainAt rest t ⟨n - 1, by omega⟩)) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨t, ht, rfl⟩
        cases t with
        | zero => left; rfl
        | succ t => right; exact ⟨t, by omega, rfl⟩
      · rintro (rfl | ⟨t, ht, rfl⟩)
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨t + 1, by omega, rfl⟩
    simp only [SaturatedChain.length, SaturatedChain.steps, List.countP_cons]
    rw [hset]
    by_cases hb : b = ⟨n - 1, by omega⟩
    · subst hb
      have hnot : u ⟨n - 1, by omega⟩ ∉ (Finset.range (rest.length + 1)).image
          (fun t => chainAt rest t ⟨n - 1, by omega⟩) := by
        simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
        intro t _ heq
        have hanti : chainAt rest t ⟨n - 1, by omega⟩ ≤ v ⟨n - 1, by omega⟩ := by
          simpa [chainAt_zero] using chainAt_idxLast_anti hn rest (Nat.zero_le t)
        have hlt : v ⟨n - 1, by omega⟩ < u ⟨n - 1, by omega⟩ := by
          have hv := congrArg (fun g : Equiv.Perm (Fin n) => g ⟨n - 1, by omega⟩) h.2.2.2
          rw [hv, Equiv.Perm.mul_apply, Equiv.swap_apply_right]; exact h.2.1
        rw [heq] at hanti
        exact not_lt.mpr hanti hlt
      rw [Finset.card_insert_of_notMem hnot, ih]
      simp
    · have ha : a ≠ ⟨n - 1, by omega⟩ := fun heq => by
        have h1 : a.1 < b.1 := h.1; have h2 := b.2; rw [heq] at h1; simp at h1; omega
      have huv : u ⟨n - 1, by omega⟩ = v ⟨n - 1, by omega⟩ := by
        have hv := congrArg (fun g : Equiv.Perm (Fin n) => g ⟨n - 1, by omega⟩) h.2.2.2
        rw [hv, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm hb)]
      have hmem : u ⟨n - 1, by omega⟩ ∈ (Finset.range (rest.length + 1)).image
          (fun t => chainAt rest t ⟨n - 1, by omega⟩) :=
        Finset.mem_image.mpr ⟨0, by simp, by rw [chainAt_zero, huv]⟩
      rw [Finset.insert_eq_of_mem hmem, ih]
      simp [hb]

namespace Canonical4231

variable {m : ℕ} (K : Canonical4231 m)

/-- For every `v` with `b < v ≤ c`, `rankCount` at `(p, v)` agrees on `K.bottom` and `K.w`,
so it is constant across the entire Bruhat interval `[K.bottom, K.w]`. -/
lemma rankCount_p_const {v : Fin m} (hbv : K.valB < v) (hvc : v ≤ K.valC)
    {z : Equiv.Perm (Fin m)} (huz : RankLe K.bottom z) (hzw : RankLe z K.w) :
    rankCount z K.p v = rankCount K.w K.p v := by
  have heq : rankCount K.bottom K.p v = rankCount K.w K.p v := by
    let Mid := Finset.univ.filter fun i : Fin m => K.idx0 < i ∧ i < K.p ∧ v ≤ K.w i
    have hbot : (Finset.univ.filter fun i : Fin m => i ≤ K.p ∧ v ≤ K.bottom i) = insert K.p Mid := by
      ext i
      simp only [Mid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hi0 : i = K.idx0
      · subst hi0
        have hnotv : ¬ (v ≤ K.idx0) := not_le.mpr (lt_trans K.val0_lt_valB hbv)
        simp [K.bottom_idx0, hnotv, ne_of_lt K.idx0_lt_p]
      · by_cases hip : i = K.p
        · subst hip; simp [K.bottom_p, hvc]
        · constructor
          · rintro ⟨hle, hvi⟩
            right
            have hi_lt : i < K.p := lt_of_le_of_ne hle hip
            have hiL' : i ≠ K.idxLast := ne_of_lt (lt_trans hi_lt (lt_trans K.p_lt_idxP1 K.idxP1_lt_idxLast))
            have hip1' : i ≠ K.idxP1 := ne_of_lt (lt_trans hi_lt K.p_lt_idxP1)
            rw [K.bottom_other hi0 hiL' hip hip1'] at hvi
            exact ⟨lt_of_le_of_ne (K.idx0_le _) (Ne.symm hi0), hi_lt, hvi⟩
          · rintro (rfl | ⟨h0i, hi_lt, hvi⟩)
            · exact absurd rfl hip
            · have hiL' : i ≠ K.idxLast := ne_of_lt (lt_trans hi_lt (lt_trans K.p_lt_idxP1 K.idxP1_lt_idxLast))
              have hip1' : i ≠ K.idxP1 := ne_of_lt (lt_trans hi_lt K.p_lt_idxP1)
              rw [K.bottom_other hi0 hiL' hip hip1']
              exact ⟨le_of_lt hi_lt, hvi⟩
    have hw : (Finset.univ.filter fun i : Fin m => i ≤ K.p ∧ v ≤ K.w i) = insert K.idx0 Mid := by
      ext i
      simp only [Mid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hi0 : i = K.idx0
      · subst hi0
        have hvL : v ≤ K.idxLast := le_of_lt (lt_of_le_of_lt hvc K.valC_lt_valLast)
        simp [K.w_idx0, hvL, K.idx0_le]
      · by_cases hip : i = K.p
        · subst hip
          have hnotv : ¬ (v ≤ K.w K.p) := not_le.mpr hbv
          simp [hnotv, ne_of_gt K.idx0_lt_p]
        · constructor
          · rintro ⟨hle, hvi⟩
            right
            exact ⟨lt_of_le_of_ne (K.idx0_le _) (Ne.symm hi0), lt_of_le_of_ne hle hip, hvi⟩
          · rintro (rfl | ⟨_, hi_lt, hvi⟩)
            · exact absurd rfl hi0
            · exact ⟨le_of_lt hi_lt, hvi⟩
    have hp_not : K.p ∉ Mid := by simp [Mid]
    have h0_not : K.idx0 ∉ Mid := by simp [Mid]
    rw [rankCount, rankCount, hbot, hw, Finset.card_insert_of_notMem hp_not,
      Finset.card_insert_of_notMem h0_not]
  have h1 := huz K.p v
  have h2 := hzw K.p v
  omega

/-- Every value `v` with `b < v < c` never changes sides relative to position `p` in `[K.bottom, K.w]`. -/
lemma symm_le_p_iff_of_between {v : Fin m} (hbv : K.valB < v) (hvc : v < K.valC)
    {z : Equiv.Perm (Fin m)} (huz : RankLe K.bottom z) (hzw : RankLe z K.w) :
    z.symm v ≤ K.p ↔ K.w.symm v ≤ K.p := by
  let v1 : Fin m := ⟨v.1 + 1, by have := hvc; have := K.valC.2; omega⟩
  have hbv1 : K.valB < v1 := lt_trans hbv (by simp [v1, Fin.lt_def])
  have hv1c : v1 ≤ K.valC := by
    have : v.1 < K.valC.1 := hvc
    simp [v1, Fin.le_def]; omega
  have hEq1 := K.rankCount_p_const hbv (le_of_lt hvc) huz hzw
  have hEq2 := K.rankCount_p_const hbv1 hv1c huz hzw
  have hdiff : ∀ x : Equiv.Perm (Fin m),
      rankCount x K.p v = rankCount x K.p v1 + if x.symm v ≤ K.p then 1 else 0 := by
    intro x
    have hiff : ∀ y : Fin m, v1 ≤ y ↔ v < y := fun y => by
      show v.1 + 1 ≤ y.1 ↔ v.1 < y.1; omega
    by_cases hx : x.symm v ≤ K.p
    · rw [ite_eq_left hx]
      have hset : (Finset.univ.filter fun i : Fin m => i ≤ K.p ∧ v ≤ x i) =
          insert (x.symm v) (Finset.univ.filter fun i : Fin m => i ≤ K.p ∧ v1 ≤ x i) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hiff]
        constructor
        · rintro ⟨hip, hvi⟩
          rcases eq_or_lt_of_le hvi with heq | hlt
          · left; exact x.injective (by simp [heq])
          · right; exact ⟨hip, hlt⟩
        · rintro (rfl | ⟨hip, hlt⟩)
          · exact ⟨hx, by simp⟩
          · exact ⟨hip, le_of_lt hlt⟩
      have hnot : x.symm v ∉ Finset.univ.filter fun i : Fin m => i ≤ K.p ∧ v1 ≤ x i := by
        simp [hiff]
      rw [rankCount, rankCount, hset, Finset.card_insert_of_notMem hnot]
    · rw [ite_eq_right hx, add_zero, rankCount, rankCount]
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]
      constructor
      · rintro ⟨hip, hvi⟩
        refine ⟨hip, lt_of_le_of_ne hvi ?_⟩
        intro heq
        have : i = x.symm v := x.injective (by simp [heq])
        exact hx (this ▸ hip)
      · rintro ⟨hip, hlt⟩
        exact ⟨hip, le_of_lt hlt⟩
  have hz := hdiff z
  have hw := hdiff K.w
  by_cases h1 : z.symm v ≤ K.p <;> by_cases h2 : K.w.symm v ≤ K.p <;> simp [h1, h2] at hz hw ⊢ <;> omega

private lemma countP_not_add_countP {α : Type*} (p : α → Bool) (l : List α) :
    l.countP (fun x => !p x) + l.countP p = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p a <;> simp <;> omega

/-- **4-Cycle Barrier Lower Bound**: for every saturated chain `C : SaturatedChain K.bottom K.w`,
`2m - 5 + |setA| + |setB| ≤ windowCount 0 (m - 2) C + windowCount 1 (m - 1) C`. -/
theorem two_window_lower_bound (C : SaturatedChain K.bottom K.w) :
    2 * m - 5 + K.setA.card + K.setB.card ≤
      windowCount 0 (m - 2) C + windowCount 1 (m - 1) C := by
  have hm : 0 < m := by have := K.hm; omega
  let s0 := C.steps.countP (fun p => decide (p.1 = K.idx0))
  let sL := C.steps.countP (fun p => decide (p.2 = K.idxLast))
  -- Relate windowCount to C.length - s0 and C.length - sL.
  have hwL : windowCount 0 (m - 2) C + sL = C.length := by
    rw [windowCount_eq_steps_countP, ← C.length_steps]
    have hcount : C.steps.countP (fun p => decide (0 ≤ p.1.1 ∧ p.2.1 ≤ m - 2)) =
        C.steps.countP (fun p => !decide (p.2 = K.idxLast)) := by
      refine List.countP_congr fun p _ => ?_
      have h2 := p.2.2
      have := K.hm
      by_cases hEq : p.2 = K.idxLast
      · rw [hEq]; simp [idxLast]; omega
      · have hne : p.2.1 ≠ m - 1 := fun h => hEq (Fin.ext h)
        simp [hEq]; omega
    rw [hcount]
    exact countP_not_add_countP (fun p : Fin m × Fin m => decide (p.2 = K.idxLast)) C.steps
  have hwR : windowCount 1 (m - 1) C + s0 = C.length := by
    rw [windowCount_eq_steps_countP, ← C.length_steps]
    have hcount : C.steps.countP (fun p => decide (1 ≤ p.1.1 ∧ p.2.1 ≤ m - 1)) =
        C.steps.countP (fun p => !decide (p.1 = K.idx0)) := by
      refine List.countP_congr fun p _ => ?_
      have h2 := p.2.2
      by_cases hEq : p.1 = K.idx0
      · rw [hEq]; simp [idx0]
      · have hne : p.1.1 ≠ 0 := fun h => hEq (Fin.ext h)
        simp [hEq]; omega
    rw [hcount]
    exact countP_not_add_countP (fun p : Fin m × Fin m => decide (p.1 = K.idx0)) C.steps
  have hlen : C.length = 2 * m - 4 := by
    rw [C.length_eq_invCount_sub, K.invCount_w_eq_bottom_add]
    omega
  -- Express s0 + 1 and sL + 1 as cardinalities of value-sets visiting idx0 and idxLast.
  let V0 := (Finset.range (C.length + 1)).image (fun t => chainAt C t K.idx0)
  let VL := (Finset.range (C.length + 1)).image (fun t => chainAt C t K.idxLast)
  have hV0_card : V0.card = s0 + 1 := card_image_chainAt_idx0 hm C
  have hVL_card : VL.card = sL + 1 := card_image_chainAt_idxLast hm C
  -- V0 avoids w(setB) and VL avoids w(setA).
  have hV0_disj : Disjoint V0 (K.setB.image K.w) := by
    rw [Finset.disjoint_left]
    intro v hv0 hvB
    rcases Finset.mem_image.mp hv0 with ⟨t, _, rfl⟩
    rcases Finset.mem_image.mp hvB with ⟨j, hjB, hj_eq⟩
    have hj' := (Finset.mem_filter.mp hjB).2
    have hbv : K.valB < K.w j := K.mem_setB_gt_valB hjB
    have hvc : K.w j < K.valC := hj'.2.2
    have ⟨huz, hzw⟩ := rankLe_chainAt C t
    have hiff := K.symm_le_p_iff_of_between hbv hvc huz hzw
    have hleft : (chainAt C t).symm (K.w j) ≤ K.p := by
      rw [hj_eq, Equiv.symm_apply_apply]; exact K.idx0_le _
    have hright : K.w.symm (K.w j) ≤ K.p := hiff.mp hleft
    rw [Equiv.symm_apply_apply] at hright
    have : j.1 ≤ K.p.1 := hright
    omega
  have hVL_disj : Disjoint VL (K.setA.image K.w) := by
    rw [Finset.disjoint_left]
    intro v hvL hvA
    rcases Finset.mem_image.mp hvL with ⟨t, _, rfl⟩
    rcases Finset.mem_image.mp hvA with ⟨i, hiA, hi_eq⟩
    have hi' := (Finset.mem_filter.mp hiA).2
    have hbv : K.valB < K.w i := hi'.2.2
    have hvc : K.w i < K.valC := K.mem_setA_lt_valC hiA
    have ⟨huz, hzw⟩ := rankLe_chainAt C t
    have hiff := K.symm_le_p_iff_of_between hbv hvc huz hzw
    have hright : K.w.symm (K.w i) ≤ K.p := by
      rw [Equiv.symm_apply_apply]; exact le_of_lt hi'.2.1
    have hleft : (chainAt C t).symm (K.w i) ≤ K.p := hiff.mpr hright
    rw [hi_eq, Equiv.symm_apply_apply] at hleft
    have : m - 1 ≤ K.p.1 := hleft
    have := K.hp_lt; omega
  have hV0_le : V0.card + K.setB.card ≤ m := by
    have hcard : (V0 ∪ K.setB.image K.w).card ≤ (Finset.univ : Finset (Fin m)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hV0_disj, Finset.card_image_of_injective _ K.w.injective,
      Finset.card_fin] at hcard
    exact hcard
  have hVL_le : VL.card + K.setA.card ≤ m := by
    have hcard : (VL ∪ K.setA.image K.w).card ≤ (Finset.univ : Finset (Fin m)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hVL_disj, Finset.card_image_of_injective _ K.w.injective,
      Finset.card_fin] at hcard
    exact hcard
  -- Show V0.card + VL.card + K.setA.card + K.setB.card < 2 * m via the 4-cycle barrier!
  suffices hstrict : V0.card + VL.card + K.setA.card + K.setB.card < 2 * m by
    have := K.hm
    omega
  by_contra hge
  push Not at hge
  have hV0_eq : V0.card + K.setB.card = m := by omega
  have hVL_eq : VL.card + K.setA.card = m := by omega
  -- Hence V0 ∪ w(setB) = univ and VL ∪ w(setA) = univ.
  have hV0_full : V0 ∪ K.setB.image K.w = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hV0_disj, Finset.card_image_of_injective _ K.w.injective,
      Fintype.card_fin]
    exact hV0_eq
  have hVL_full : VL ∪ K.setA.image K.w = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hVL_disj, Finset.card_image_of_injective _ K.w.injective,
      Fintype.card_fin]
    exact hVL_eq
  have hb_not_A : K.valB ∉ K.setA.image K.w := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro i hi heq; exact absurd heq (ne_of_gt (Finset.mem_filter.mp hi).2.2.2)
  have hc_not_A : K.valC ∉ K.setA.image K.w := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro i hi heq; exact absurd heq (ne_of_lt (K.mem_setA_lt_valC hi))
  have hb_not_B : K.valB ∉ K.setB.image K.w := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro j hj heq; exact absurd heq (ne_of_gt (K.mem_setB_gt_valB hj))
  have hc_not_B : K.valC ∉ K.setB.image K.w := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro j hj heq; exact absurd heq (ne_of_lt (Finset.mem_filter.mp hj).2.2.2)
  have hb_V0 : K.valB ∈ V0 := by
    have hmem : K.valB ∈ V0 ∪ K.setB.image K.w := by rw [hV0_full]; exact Finset.mem_univ _
    exact (Finset.mem_union.mp hmem).resolve_right hb_not_B
  have hc_V0 : K.valC ∈ V0 := by
    have hmem : K.valC ∈ V0 ∪ K.setB.image K.w := by rw [hV0_full]; exact Finset.mem_univ _
    exact (Finset.mem_union.mp hmem).resolve_right hc_not_B
  have hb_VL : K.valB ∈ VL := by
    have hmem : K.valB ∈ VL ∪ K.setA.image K.w := by rw [hVL_full]; exact Finset.mem_univ _
    exact (Finset.mem_union.mp hmem).resolve_right hb_not_A
  have hc_VL : K.valC ∈ VL := by
    have hmem : K.valC ∈ VL ∪ K.setA.image K.w := by rw [hVL_full]; exact Finset.mem_univ _
    exact (Finset.mem_union.mp hmem).resolve_right hc_not_A
  rcases Finset.mem_image.mp hb_V0 with ⟨t0b, _, ht0b⟩
  rcases Finset.mem_image.mp hc_V0 with ⟨t0c, _, ht0c⟩
  rcases Finset.mem_image.mp hb_VL with ⟨t1b, _, ht1b⟩
  rcases Finset.mem_image.mp hc_VL with ⟨t1c, _, ht1c⟩
  -- 1. t0b < t0c (value at idx0 is monotone increasing).
  have h1 : t0b < t0c := by
    by_contra hle; push Not at hle
    have hmono : chainAt C t0c K.idx0 ≤ chainAt C t0b K.idx0 := chainAt_idx0_mono hm C hle
    rw [ht0b, ht0c] at hmono
    exact not_lt.mpr hmono K.valB_lt_valC
  -- 2. t1c < t1b (value at idxLast is monotone decreasing).
  have h2 : t1c < t1b := by
    by_contra hle; push Not at hle
    have hanti : chainAt C t1c K.idxLast ≤ chainAt C t1b K.idxLast := chainAt_idxLast_anti hm C hle
    rw [ht1b, ht1c] at hanti
    exact not_lt.mpr hanti K.valB_lt_valC
  -- 3. Persistence of `p < (chainAt C t).symm valC` yields `t0c < t1c`.
  have hc_persist : ∀ t t' : ℕ, t ≤ t' →
      K.p < (chainAt C t).symm K.valC → K.p < (chainAt C t').symm K.valC := by
    intro t t' hle
    induction hle with
    | refl => exact id
    | @step k _ ih =>
      intro hgt
      have hk := ih hgt
      by_cases hlt : k < C.length
      · obtain ⟨a, b, hcov⟩ := chainAt_step C hlt
        have hrc_k := K.rankCount_p_const K.valB_lt_valC le_rfl (rankLe_chainAt C k).1 (rankLe_chainAt C k).2
        have hrc_k1 := K.rankCount_p_const K.valB_lt_valC le_rfl (rankLe_chainAt C (k + 1)).1 (rankLe_chainAt C (k + 1)).2
        have hstep_rc := rankCount_swap_of_lt (chainAt C k) hcov.1 hcov.2.1 K.p K.valC
        rw [← hcov.2.2.2] at hstep_rc
        have hno_cross : ¬ (a ≤ K.p ∧ K.p < b ∧ chainAt C k a < K.valC ∧ K.valC ≤ chainAt C k b) := by
          intro hbox
          rw [ite_eq_left hbox] at hstep_rc
          omega
        have hsymm_next : (chainAt C (k + 1)).symm K.valC =
            Equiv.swap a b ((chainAt C k).symm K.valC) := by
          apply (chainAt C (k + 1)).injective
          rw [Equiv.apply_symm_apply, hcov.2.2.2, Equiv.Perm.mul_apply, Equiv.swap_apply_self,
            Equiv.apply_symm_apply]
        rw [hsymm_next]
        by_cases hya : (chainAt C k).symm K.valC = a
        · rw [hya, Equiv.swap_apply_left]; exact lt_trans (hya ▸ hk) hcov.1
        · by_cases hyb : (chainAt C k).symm K.valC = b
          · rw [hyb, Equiv.swap_apply_right]
            by_contra hap; push Not at hap
            have hvalb : chainAt C k b = K.valC := by rw [← hyb, Equiv.apply_symm_apply]
            exact hno_cross ⟨hap, hyb ▸ hk, hvalb ▸ hcov.2.1, le_of_eq hvalb.symm⟩
          · rw [Equiv.swap_apply_of_ne_of_ne hya hyb]; exact hk
      · rwa [chainAt_of_ge C (by omega), ← chainAt_of_ge C (show C.length ≤ k by omega)]
  have h3 : t0c < t1c := by
    by_contra hle; push Not at hle
    have hgt : K.p < (chainAt C t1c).symm K.valC := by
      have : (chainAt C t1c).symm K.valC = K.idxLast := by
        rw [← ht1c, Equiv.symm_apply_apply]
      rw [this]; exact lt_trans K.p_lt_idxP1 K.idxP1_lt_idxLast
    have hgt0 := hc_persist t1c t0c hle hgt
    have : (chainAt C t0c).symm K.valC = K.idx0 := by
      rw [← ht0c, Equiv.symm_apply_apply]
    rw [this] at hgt0
    exact not_lt.mpr (K.idx0_le K.p) hgt0
  -- 4. Persistence of `(chainAt C t).symm valB ≤ p` yields `t1b < t0b`.
  let b1 : Fin m := ⟨K.valB.1 + 1, by have := K.valB_lt_valC; have := K.valC.2; omega⟩
  have hbb1 : K.valB < b1 := by simp [b1, Fin.lt_def]
  have hb1c : b1 ≤ K.valC := by
    have : K.valB.1 < K.valC.1 := K.valB_lt_valC
    simp [b1, Fin.le_def]; omega
  have hb_persist : ∀ t t' : ℕ, t ≤ t' →
      (chainAt C t).symm K.valB ≤ K.p → (chainAt C t').symm K.valB ≤ K.p := by
    intro t t' hle
    induction hle with
    | refl => exact id
    | @step k _ ih =>
      intro hlep
      have hk := ih hlep
      by_cases hlt : k < C.length
      · obtain ⟨a, b, hcov⟩ := chainAt_step C hlt
        have hrc_k := K.rankCount_p_const hbb1 hb1c (rankLe_chainAt C k).1 (rankLe_chainAt C k).2
        have hrc_k1 := K.rankCount_p_const hbb1 hb1c (rankLe_chainAt C (k + 1)).1 (rankLe_chainAt C (k + 1)).2
        have hstep_rc := rankCount_swap_of_lt (chainAt C k) hcov.1 hcov.2.1 K.p b1
        rw [← hcov.2.2.2] at hstep_rc
        have hno_cross : ¬ (a ≤ K.p ∧ K.p < b ∧ chainAt C k a < b1 ∧ b1 ≤ chainAt C k b) := by
          intro hbox
          rw [ite_eq_left hbox] at hstep_rc
          omega
        have hsymm_next : (chainAt C (k + 1)).symm K.valB =
            Equiv.swap a b ((chainAt C k).symm K.valB) := by
          apply (chainAt C (k + 1)).injective
          rw [Equiv.apply_symm_apply, hcov.2.2.2, Equiv.Perm.mul_apply, Equiv.swap_apply_self,
            Equiv.apply_symm_apply]
        rw [hsymm_next]
        by_cases hya : (chainAt C k).symm K.valB = a
        · rw [hya, Equiv.swap_apply_left]
          by_contra hbp; push Not at hbp
          have hvala : chainAt C k a = K.valB := by rw [← hya, Equiv.apply_symm_apply]
          have hb1_le : b1 ≤ chainAt C k b := by
            have : K.valB.1 < (chainAt C k b).1 := hvala ▸ hcov.2.1
            simp [b1, Fin.le_def]; omega
          exact hno_cross ⟨hya ▸ hk, hbp, hvala ▸ hbb1, hb1_le⟩
        · by_cases hyb : (chainAt C k).symm K.valB = b
          · rw [hyb, Equiv.swap_apply_right]; exact le_trans (le_of_lt hcov.1) (hyb ▸ hk)
          · rw [Equiv.swap_apply_of_ne_of_ne hya hyb]; exact hk
      · rwa [chainAt_of_ge C (by omega), ← chainAt_of_ge C (show C.length ≤ k by omega)]
  have h4 : t1b < t0b := by
    by_contra hle; push Not at hle
    have hlep : (chainAt C t0b).symm K.valB ≤ K.p := by
      have : (chainAt C t0b).symm K.valB = K.idx0 := by
        rw [← ht0b, Equiv.symm_apply_apply]
      rw [this]; exact K.idx0_le K.p
    have hlep1 := hb_persist t0b t1b hle hlep
    have : (chainAt C t1b).symm K.valB = K.idxLast := by
      rw [← ht1b, Equiv.symm_apply_apply]
    rw [this] at hlep1
    have : m - 1 ≤ K.p.1 := hlep1
    have := K.hp_lt; omega
  omega

end Canonical4231

end FourCycleBarrier

section WitnessChains

namespace Canonical4231

variable {m : ℕ} (K : Canonical4231 m)

/-- The active values `{0, ..., m - 2} \ w(setA)` rotated downward to build `C_L`. -/
private def valSetV : Finset (Fin m) :=
  (Finset.univ.erase K.idxLast) \ (K.setA.image K.w)

private lemma setA_image_subset_erase_last :
    K.setA.image K.w ⊆ Finset.univ.erase K.idxLast := by
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
  exact Finset.mem_erase.mpr ⟨ne_of_lt (lt_trans (K.mem_setA_lt_valC hi) K.valC_lt_valLast),
    Finset.mem_univ _⟩

private lemma card_valSetV : K.valSetV.card = m - 1 - K.setA.card := by
  rw [valSetV, Finset.card_sdiff]
  have hinter : K.setA.image K.w ∩ Finset.univ.erase K.idxLast = K.setA.image K.w :=
    Finset.inter_eq_left.mpr K.setA_image_subset_erase_last
  rw [hinter, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
    Finset.card_image_of_injective _ K.w.injective]

private lemma idx0_mem_valSetV : K.idx0 ∈ K.valSetV := by
  rw [valSetV, Finset.mem_sdiff]
  refine ⟨Finset.mem_erase.mpr ⟨ne_of_lt K.idx0_lt_idxLast, Finset.mem_univ _⟩, ?_⟩
  simp only [Finset.mem_image, not_exists, not_and]
  intro i hi heq
  exact absurd (heq ▸ (Finset.mem_filter.mp hi).2.2.2) (not_lt.mpr (K.idx0_le _))

private lemma valLastPred_mem_valSetV : (⟨m - 2, by have := K.hm; omega⟩ : Fin m) ∈ K.valSetV := by
  rw [valSetV, Finset.mem_sdiff]
  refine ⟨Finset.mem_erase.mpr ⟨by intro h; have h1 : m - 2 = m - 1 := congrArg Fin.val h; have := K.hm; omega,
    Finset.mem_univ _⟩, ?_⟩
  simp only [Finset.mem_image, not_exists, not_and]
  intro i hi heq
  have hlt : K.w i < K.valC := K.mem_setA_lt_valC hi
  have hlt2 : K.valC < K.idxLast := K.valC_lt_valLast
  have h1 : (K.w i).1 < K.valC.1 := hlt
  have h2 : K.valC.1 < m - 1 := hlt2
  have h3 : (K.w i).1 = m - 2 := congrArg Fin.val heq
  omega

private lemma card_valSetV_ge_two : 2 ≤ K.valSetV.card := by
  have hsub : ({K.idx0, ⟨m - 2, by have := K.hm; omega⟩} : Finset (Fin m)) ⊆ K.valSetV := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact K.idx0_mem_valSetV
    · exact K.valLastPred_mem_valSetV
  have hne : K.idx0 ≠ (⟨m - 2, by have := K.hm; omega⟩ : Fin m) := by
    intro h; have h1 : (0 : ℕ) = m - 2 := congrArg Fin.val h; have := K.hm; omega
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at h2
  exact h2

/-- Sorted enumeration `v_0 < v_1 < ⋯ < v_{r-1}` of `valSetV`. -/
private noncomputable def enumV : Fin K.valSetV.card ↪o Fin m :=
  K.valSetV.orderEmbOfFin rfl

private lemma enumV_zero : K.enumV ⟨0, by have := K.card_valSetV_ge_two; omega⟩ = K.idx0 := by
  have hmem : K.idx0 ∈ Set.range K.enumV := by
    rw [enumV, Finset.range_orderEmbOfFin]; exact K.idx0_mem_valSetV
  rcases hmem with ⟨t, ht⟩
  have hle : K.enumV ⟨0, by have := K.card_valSetV_ge_two; omega⟩ ≤ K.enumV t :=
    K.enumV.monotone (Nat.zero_le t.1)
  rw [ht] at hle
  exact le_antisymm hle (K.idx0_le _)

private lemma enumV_last :
    K.enumV ⟨K.valSetV.card - 1, by have := K.card_valSetV_ge_two; omega⟩ =
      ⟨m - 2, by have := K.hm; omega⟩ := by
  have hmem : (⟨m - 2, by have := K.hm; omega⟩ : Fin m) ∈ Set.range K.enumV := by
    rw [enumV, Finset.range_orderEmbOfFin]; exact K.valLastPred_mem_valSetV
  rcases hmem with ⟨t, ht⟩
  have hle1 : K.enumV t ≤ K.enumV ⟨K.valSetV.card - 1, by have := K.card_valSetV_ge_two; omega⟩ :=
    K.enumV.monotone (by show t.1 ≤ K.valSetV.card - 1; have := t.2; omega)
  rw [ht] at hle1
  have hmem_last : K.enumV ⟨K.valSetV.card - 1, by have := K.card_valSetV_ge_two; omega⟩ ∈ K.valSetV :=
    Finset.orderEmbOfFin_mem _ rfl _
  have hne : K.enumV ⟨K.valSetV.card - 1, by have := K.card_valSetV_ge_two; omega⟩ ≠ K.idxLast :=
    (Finset.mem_erase.mp (Finset.mem_sdiff.mp hmem_last).1).1
  have hle2 : K.enumV ⟨K.valSetV.card - 1, by have := K.card_valSetV_ge_two; omega⟩ ≤
      ⟨m - 2, by have := K.hm; omega⟩ := by
    have hlt := (K.enumV ⟨K.valSetV.card - 1, by have := K.card_valSetV_ge_two; omega⟩).2
    have hne' : (K.enumV ⟨K.valSetV.card - 1, by have := K.card_valSetV_ge_two; omega⟩).1 ≠ m - 1 :=
      fun h => hne (Fin.ext h)
    show (K.enumV ⟨K.valSetV.card - 1, by have := K.card_valSetV_ge_two; omega⟩).1 ≤ m - 2; omega
  exact le_antisymm hle2 hle1

/-- Cyclic downward shift on indices `0, 1, ..., s` in `Fin r`. -/
private def cycShiftIdx {r : ℕ} (s : Fin r) : Equiv.Perm (Fin r) where
  toFun t :=
    if h0 : t.1 = 0 then s
    else if hle : t.1 ≤ s.1 then ⟨t.1 - 1, by have := t.2; omega⟩
    else t
  invFun t :=
    if hlt : t.1 < s.1 then ⟨t.1 + 1, by have := s.2; omega⟩
    else if heq : t.1 = s.1 then ⟨0, by have := s.2; omega⟩
    else t
  left_inv t := by
    dsimp only
    by_cases h0 : t.1 = 0
    · rw [dite_eq_left h0, dite_eq_right (lt_irrefl _), dite_eq_left rfl]; exact Fin.ext h0.symm
    · rw [dite_eq_right h0]
      by_cases hle : t.1 ≤ s.1
      · rw [dite_eq_left hle, dite_eq_left (show t.1 - 1 < s.1 by omega)]
        exact Fin.ext (by change t.1 - 1 + 1 = t.1; omega)
      · rw [dite_eq_right hle, dite_eq_right (by omega), dite_eq_right (by omega)]
  right_inv t := by
    dsimp only
    by_cases hlt : t.1 < s.1
    · rw [dite_eq_left hlt, dite_eq_right (show ¬ (t.1 + 1 = 0) by omega),
        dite_eq_left (show t.1 + 1 ≤ s.1 by omega)]
      exact Fin.ext (by change t.1 + 1 - 1 = t.1; omega)
    · rw [dite_eq_right hlt]
      by_cases heq : t.1 = s.1
      · rw [dite_eq_left heq, dite_eq_left rfl]; exact Fin.ext heq.symm
      · rw [dite_eq_right heq, dite_eq_right (by omega), dite_eq_right (by omega)]

/-- Cyclic downward shift on the prefix `{v_0, ..., v_s}` of `valSetV` (for `s < r`). -/
private noncomputable def cycShift (s : Fin K.valSetV.card) : Equiv.Perm (Fin m) where
  toFun y :=
    if h : ∃ t : Fin K.valSetV.card, K.enumV t = y then K.enumV (cycShiftIdx s h.choose) else y
  invFun y :=
    if h : ∃ t : Fin K.valSetV.card, K.enumV t = y then K.enumV ((cycShiftIdx s).symm h.choose) else y
  left_inv y := by
    dsimp only
    by_cases h : ∃ t : Fin K.valSetV.card, K.enumV t = y
    · rw [dite_eq_left h]
      have h2 : ∃ t' : Fin K.valSetV.card, K.enumV t' = K.enumV (cycShiftIdx s h.choose) :=
        ⟨cycShiftIdx s h.choose, rfl⟩
      rw [dite_eq_left h2, K.enumV.injective h2.choose_spec, Equiv.symm_apply_apply, h.choose_spec]
    · rw [dite_eq_right h, dite_eq_right h]
  right_inv y := by
    dsimp only
    by_cases h : ∃ t : Fin K.valSetV.card, K.enumV t = y
    · rw [dite_eq_left h]
      have h2 : ∃ t' : Fin K.valSetV.card, K.enumV t' = K.enumV ((cycShiftIdx s).symm h.choose) :=
        ⟨(cycShiftIdx s).symm h.choose, rfl⟩
      rw [dite_eq_left h2, K.enumV.injective h2.choose_spec, Equiv.apply_symm_apply, h.choose_spec]
    · rw [dite_eq_right h, dite_eq_right h]

private lemma cycShift_enumV (s t : Fin K.valSetV.card) :
    K.cycShift s (K.enumV t) =
      if t.1 = 0 then K.enumV s
      else if t.1 ≤ s.1 then K.enumV ⟨t.1 - 1, by omega⟩
      else K.enumV t := by
  change (if h : ∃ t' : Fin K.valSetV.card, K.enumV t' = K.enumV t then
    K.enumV (cycShiftIdx s h.choose) else _) = _
  have h : ∃ t' : Fin K.valSetV.card, K.enumV t' = K.enumV t := ⟨t, rfl⟩
  rw [dite_eq_left h, K.enumV.injective h.choose_spec]
  dsimp [cycShiftIdx]
  by_cases h1 : t.1 = 0
  · simp [h1]
  · by_cases h2 : t.1 ≤ s.1
    · simp [h1, h2]
    · simp [h1, h2]

private lemma cycShift_not_mem (s : Fin K.valSetV.card) {y : Fin m} (hy : y ∉ K.valSetV) :
    K.cycShift s y = y := by
  have hnot : ¬ ∃ t : Fin K.valSetV.card, K.enumV t = y := by
    rintro ⟨t, rfl⟩
    exact hy (Finset.orderEmbOfFin_mem _ rfl t)
  change (if h : ∃ t : Fin K.valSetV.card, K.enumV t = y then _ else y) = y
  rw [dite_eq_right hnot]

private lemma cycShift_zero : K.cycShift ⟨0, by have := K.card_valSetV_ge_two; omega⟩ = 1 := by
  apply Equiv.ext; intro y
  by_cases hy : y ∈ K.valSetV
  · have hmem : y ∈ Set.range K.enumV := by rw [enumV, Finset.range_orderEmbOfFin]; exact hy
    rcases hmem with ⟨t, rfl⟩
    rw [K.cycShift_enumV]
    by_cases h0 : t.1 = 0
    · rw [ite_eq_left h0]; exact congrArg K.enumV (Fin.ext h0.symm)
    · rw [ite_eq_right h0, ite_eq_right (by dsimp; omega)]; rfl
  · exact K.cycShift_not_mem _ hy

/-- Explicit Bruhat cover step from `cycShift (s + 1) * w` to `cycShift s * w` touching `idxLast`. -/
private lemma cycShift_step_cover (s : ℕ) (hs : s + 1 < K.valSetV.card) :
    let q := K.w.symm (K.enumV ⟨s + 1, hs⟩)
    BruhatCoverStep
      (K.cycShift ⟨s + 1, hs⟩ * K.w)
      (K.cycShift ⟨s, by omega⟩ * K.w)
      q K.idxLast := by
  intro q
  have hwq : K.w q = K.enumV ⟨s + 1, hs⟩ := Equiv.apply_symm_apply _ _
  have hq_ne_last : q ≠ K.idxLast := by
    intro heq
    have h1 : K.w q = K.idx0 := by rw [heq, K.w_idxLast]
    have h2 : K.enumV ⟨s + 1, hs⟩ = K.enumV ⟨0, by omega⟩ := by
      rw [← hwq, h1, K.enumV_zero]
    have := congrArg Fin.val (K.enumV.injective h2)
    simp at this
  have hq_lt_last : q < K.idxLast := lt_of_le_of_ne (K.le_idxLast _) hq_ne_last
  have hval_q : (K.cycShift ⟨s + 1, hs⟩ * K.w) q = K.enumV ⟨s, by omega⟩ := by
    rw [Equiv.Perm.mul_apply, hwq, K.cycShift_enumV]
    simp
  have hval_last : (K.cycShift ⟨s + 1, hs⟩ * K.w) K.idxLast = K.enumV ⟨s + 1, hs⟩ := by
    rw [Equiv.Perm.mul_apply, K.w_idxLast, ← K.enumV_zero, K.cycShift_enumV]
    simp
  refine ⟨hq_lt_last, ?_, ?_, ?_⟩
  · rw [hval_q, hval_last]
    exact K.enumV.lt_iff_lt.mpr (by simp [Fin.lt_def])
  · intro j hqj hjL ⟨h1, h2⟩
    rw [hval_q] at h1
    rw [hval_last] at h2
    -- Value `v = (cycShift (s+1) * w) j` lies strictly between consecutive elements of `valSetV`,
    -- hence `v ∈ setA.image w`, forcing `j ∈ setA` and then `q ∈ setA`, contradiction!
    set v := (K.cycShift ⟨s + 1, hs⟩ * K.w) j
    have hv_not_V : v ∉ K.valSetV := by
      intro hvV
      have hmem : v ∈ Set.range K.enumV := by rw [enumV, Finset.range_orderEmbOfFin]; exact hvV
      rcases hmem with ⟨t, ht⟩
      rw [← ht] at h1 h2
      have ht1 : s < t.1 := K.enumV.lt_iff_lt.mp h1
      have ht2 : t.1 < s + 1 := K.enumV.lt_iff_lt.mp h2
      omega
    have hv_ne_last : v ≠ K.idxLast := by
      have hv_lt : v < K.enumV ⟨s + 1, hs⟩ := h2
      have he_le : K.enumV ⟨s + 1, hs⟩ < K.idxLast :=
        lt_of_le_of_ne (by simp [idxLast, Fin.le_def]; omega)
          (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem _ rfl _)).1).1
      exact ne_of_lt (lt_trans hv_lt he_le)
    have hv_A : v ∈ K.setA.image K.w := by
      by_contra hnotA
      exact hv_not_V (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hv_ne_last, Finset.mem_univ _⟩, hnotA⟩)
    -- Since cycShift fixes values outside valSetV (and in particular `v`), `K.w j = v`.
    have hwj : K.w j = v := by
      have hv_inv : K.cycShift ⟨s + 1, hs⟩ v = v := K.cycShift_not_mem _ hv_not_V
      have hact : K.cycShift ⟨s + 1, hs⟩ (K.w j) = v := rfl
      exact (K.cycShift ⟨s + 1, hs⟩).injective (hact.trans hv_inv.symm)
    rcases Finset.mem_image.mp hv_A with ⟨j', hj'A, hj'_eq⟩
    have hj_eq : j' = j := K.w.injective (hj'_eq.trans hwj.symm)
    subst hj_eq
    have hjA' := (Finset.mem_filter.mp hj'A).2
    -- Now `q < j' < p` and `q ≠ 0` (since `w q ∈ valSetV` whereas `w 0 = m - 1 ∉ valSetV`).
    have hq_ne0 : q ≠ K.idx0 := by
      intro heq
      have h1 : K.enumV ⟨s + 1, hs⟩ = K.idxLast := by rw [← hwq, heq, K.w_idx0]
      exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem _ rfl _)).1).1 h1
    have hq_pos : 0 < q.1 := by
      have : q.1 ≠ 0 := fun h => hq_ne0 (Fin.ext h)
      omega
    have hq_lt_p : q.1 < K.p.1 := lt_trans hqj hjA'.2.1
    have hq_gt_b : K.valB < K.w q := by
      rw [hwq]
      exact lt_trans hjA'.2.2 (hwj.symm ▸ h2)
    have hq_in_A : q ∈ K.setA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_pos, hq_lt_p, hq_gt_b⟩
    have hwq_in_A : K.w q ∈ K.setA.image K.w := Finset.mem_image.mpr ⟨q, hq_in_A, rfl⟩
    rw [hwq] at hwq_in_A
    exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem _ rfl _)).2 hwq_in_A
  · apply Equiv.ext; intro i
    simp only [Equiv.Perm.mul_apply]
    by_cases hiq : i = q
    · subst hiq
      rw [Equiv.swap_apply_left, K.w_idxLast, ← K.enumV_zero, hwq, K.cycShift_enumV, K.cycShift_enumV]
      simp
    · by_cases hiL : i = K.idxLast
      · subst hiL
        rw [Equiv.swap_apply_right, K.w_idxLast, ← K.enumV_zero, hwq, K.cycShift_enumV, K.cycShift_enumV]
        simp
      · rw [Equiv.swap_apply_of_ne_of_ne hiq hiL]
        by_cases hwi : K.w i ∈ K.valSetV
        · have hmem : K.w i ∈ Set.range K.enumV := by rw [enumV, Finset.range_orderEmbOfFin]; exact hwi
          rcases hmem with ⟨t, ht⟩
          rw [← ht, K.cycShift_enumV, K.cycShift_enumV]
          have ht0 : t.1 ≠ 0 := by
            intro h0
            have hwi0 : K.w i = K.idx0 := by
              rw [← ht, show t = ⟨0, by omega⟩ from Fin.ext h0, K.enumV_zero]
            exact hiL (K.w.injective (hwi0.trans K.w_idxLast.symm))
          have hts1 : t.1 ≠ s + 1 := by
            intro h1
            have : K.w i = K.w q := by rw [← ht, show t = ⟨s + 1, hs⟩ from Fin.ext h1, hwq]
            exact hiq (K.w.injective this)
          by_cases hle : t.1 ≤ s
          · simp [ht0, hle, Nat.le_succ_of_le hle]
          · have hnot : ¬ (t.1 ≤ s + 1) := by omega
            simp [ht0, hle, hnot]
        · rw [K.cycShift_not_mem _ hwi, K.cycShift_not_mem _ hwi]

/-- Build the tail saturated chain from `cycShift s * w` to `w` of length `s`, with every step
touching `idxLast`. -/
private noncomputable def tailChain (K : Canonical4231 m) : ∀ (s : ℕ) (hs : s < K.valSetV.card),
    SaturatedChain (K.cycShift ⟨s, hs⟩ * K.w) K.w
  | 0, hs =>
    have h0 : K.cycShift ⟨0, hs⟩ * K.w = K.w := by rw [K.cycShift_zero, one_mul]
    (SaturatedChain.nil K.w).cast h0.symm rfl
  | s + 1, hs =>
    .cons (K.w.symm (K.enumV ⟨s + 1, hs⟩)) K.idxLast (K.cycShift_step_cover s hs)
      (K.tailChain s (by omega))

private lemma tailChain_windowCount_zero (s : ℕ) (hs : s < K.valSetV.card) :
    windowCount 0 (m - 2) (K.tailChain s hs) = 0 := by
  induction s with
  | zero =>
    rw [windowCount_eq_steps_countP]
    simp [tailChain, SaturatedChain.steps]
  | succ s ih =>
    simp only [tailChain, windowCount, ih (by omega), add_zero]
    have hnot : ¬ (0 ≤ (K.w.symm (K.enumV ⟨s + 1, hs⟩)).1 ∧ K.idxLast.1 ≤ m - 2) := by
      have := K.hm; simp [idxLast]; omega
    rw [ite_eq_right hnot]

private lemma tailChain_length (s : ℕ) (hs : s < K.valSetV.card) :
    (K.tailChain s hs).length = s := by
  induction s with
  | zero =>
    rw [← SaturatedChain.length_steps]
    simp [tailChain, SaturatedChain.steps]
  | succ s ih =>
    simp [tailChain, SaturatedChain.length, ih (by omega)]

/-- Key rank inequality `RankLe K.bottom zDag` where `zDag = zStar * swap 0 (m - 1)`. -/
private lemma rankLe_bottom_zDag :
    let zStar := K.cycShift ⟨K.valSetV.card - 1, by have := K.card_valSetV_ge_two; omega⟩ * K.w
    let zDag := zStar * Equiv.swap K.idx0 K.idxLast
    RankLe K.bottom zDag := by
  intro zStar zDag r c
  have hzStar_0 : zStar K.idx0 = K.idxLast := by
    rw [Equiv.Perm.mul_apply, K.w_idx0]
    exact K.cycShift_not_mem _ (fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl)
  have hzStar_L : zStar K.idxLast = ⟨m - 2, by have := K.hm; omega⟩ := by
    rw [Equiv.Perm.mul_apply, K.w_idxLast, ← K.enumV_zero, K.cycShift_enumV]
    simp [K.enumV_last]
  have hzDag_0 : zDag K.idx0 = ⟨m - 2, by have := K.hm; omega⟩ := by
    simp [zDag, Equiv.Perm.mul_apply, hzStar_L]
  have hzDag_L : zDag K.idxLast = K.idxLast := by
    simp [zDag, Equiv.Perm.mul_apply, hzStar_0]
  have hzDag_mid : ∀ i : Fin m, i ≠ K.idx0 → i ≠ K.idxLast → zDag i = zStar i := fun i h0 hL => by
    simp [zDag, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h0 hL]
  -- Boundary cases: r = idxLast, c = idx0, c = idxLast.
  by_cases hrL : r = K.idxLast
  · subst hrL
    have hall : ∀ x : Equiv.Perm (Fin m),
        rankCount x K.idxLast c = (Finset.univ.filter fun y : Fin m => c ≤ y).card := by
      intro x
      rw [rankCount]
      refine Finset.card_bij (fun i _ => x i) ?_ (fun _ _ _ _ h => x.injective h) ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨x.symm y, ?_, Equiv.apply_symm_apply _ _⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        exact ⟨K.le_idxLast _, hy⟩
    rw [hall K.bottom, hall zDag]
  by_cases hc0 : c = K.idx0
  · subst hc0
    have hall : ∀ x : Equiv.Perm (Fin m),
        rankCount x r K.idx0 = (Finset.univ.filter fun i : Fin m => i ≤ r).card := by
      intro x; rw [rankCount]; congr 1; ext i; simp [K.idx0_le]
    rw [hall K.bottom, hall zDag]
  by_cases hcL : c = K.idxLast
  · subst hcL
    have hzero : ∀ x : Equiv.Perm (Fin m), x K.idxLast = K.idxLast → rankCount x r K.idxLast = 0 := by
      intro x hxL
      rw [rankCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ ⟨hir, hLi⟩
      have hxi : x i = K.idxLast := le_antisymm (K.le_idxLast _) hLi
      have hiL : i = K.idxLast := x.injective (hxi.trans hxL.symm)
      subst hiL
      exact hrL (le_antisymm (K.le_idxLast _) hir)
    rw [hzero K.bottom K.bottom_idxLast, hzero zDag hzDag_L]
  -- Interior case: r < idxLast and 0 < c ≤ m - 2.
  have hr_lt_L : r < K.idxLast := lt_of_le_of_ne (K.le_idxLast _) hrL
  have hc_pos : K.idx0 < c := lt_of_le_of_ne (K.idx0_le _) (Ne.symm hc0)
  have hc_le_pred : c ≤ ⟨m - 2, by have := K.hm; omega⟩ := by
    have h1 := c.2
    have h2 : c.1 ≠ m - 1 := fun h => hcL (Fin.ext h)
    show c.1 ≤ m - 2; omega
  let Au := Finset.univ.filter fun i : Fin m => i ≤ r ∧ c ≤ K.bottom i
  let Az := Finset.univ.filter fun i : Fin m => i ≤ r ∧ c ≤ zDag i
  have h0_mem_Az : K.idx0 ∈ Az := by
    simp only [Az, Finset.mem_filter, Finset.mem_univ, true_and, hzDag_0]
    exact ⟨K.idx0_le _, hc_le_pred⟩
  have h0_not_Au : K.idx0 ∉ Au := by
    simp only [Au, Finset.mem_filter, Finset.mem_univ, true_and, K.bottom_idx0]
    exact fun h => not_lt.mpr h.2 hc_pos
  -- Core comparison helper: for any 0 < i < m - 1, `c ≤ w i ∧ ¬ (c ≤ zDag i)` holds for AT MOST ONE `i`!
  have hbad_unique : ∃ i_bad : Fin m, ∀ i : Fin m,
      K.idx0 < i → i < K.idxLast → c ≤ K.w i → ¬ (c ≤ zDag i) → i = i_bad := by
    -- Pick the smallest `t : Fin r` with `c ≤ enumV t` (which exists because `c ≤ m - 2 = enumV last`).
    let T := Finset.univ.filter fun t : Fin K.valSetV.card => c ≤ K.enumV t
    have hTne : T.Nonempty := ⟨⟨K.valSetV.card - 1, by have := K.card_valSetV_ge_two; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, K.enumV_last.symm ▸ hc_le_pred⟩⟩
    let t0 := T.min' hTne
    refine ⟨K.w.symm (K.enumV t0), fun i hi0 hiL hcwi hnot => ?_⟩
    have hwi_V : K.w i ∈ K.valSetV := by
      by_contra hnotV
      have heq : zDag i = K.w i := by
        rw [hzDag_mid i (ne_of_gt hi0) (ne_of_lt hiL), Equiv.Perm.mul_apply, K.cycShift_not_mem _ hnotV]
      exact hnot (heq ▸ hcwi)
    have hmem : K.w i ∈ Set.range K.enumV := by rw [enumV, Finset.range_orderEmbOfFin]; exact hwi_V
    rcases hmem with ⟨t, ht⟩
    have ht_pos : 0 < t.1 := by
      by_contra h0
      have ht0 : t = ⟨0, by have := t.2; omega⟩ := Fin.ext (by change t.1 = 0; omega)
      rw [ht0, K.enumV_zero] at ht
      exact not_lt.mpr (ht ▸ hcwi) hc_pos
    have hzdi : zDag i = K.enumV ⟨t.1 - 1, by omega⟩ := by
      rw [hzDag_mid i (ne_of_gt hi0) (ne_of_lt hiL), Equiv.Perm.mul_apply, ← ht, K.cycShift_enumV]
      have ht2 := t.2
      have hle : t.1 ≤ K.valSetV.card - 1 := by omega
      simp [show t.1 ≠ 0 by omega, hle]
    have ht_mem : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.symm ▸ hcwi⟩
    have ht0_le : t0 ≤ t := Finset.min'_le T t ht_mem
    have ht_le_t0 : t ≤ t0 := by
      by_contra hgt; push Not at hgt
      have hpred_ge : t0 ≤ ⟨t.1 - 1, by omega⟩ := by
        have : t0.1 < t.1 := hgt; show t0.1 ≤ t.1 - 1; omega
      have h1 : c ≤ K.enumV t0 := (Finset.mem_filter.mp (Finset.min'_mem T hTne)).2
      have h2 : K.enumV t0 ≤ K.enumV ⟨t.1 - 1, by omega⟩ := K.enumV.monotone hpred_ge
      exact hnot (hzdi ▸ le_trans h1 h2)
    have ht_eq : t = t0 := le_antisymm ht_le_t0 ht0_le
    exact K.w.injective (by rw [← ht, ht_eq, Equiv.apply_symm_apply])
  -- Helper: if Au.card ≤ #{0 < i ≤ r | c ≤ w i}, then Au.card ≤ Az.card!
  have hfrom_w : Au.card ≤ (Finset.univ.filter fun i : Fin m => K.idx0 < i ∧ i ≤ r ∧ c ≤ K.w i).card →
      Au.card ≤ Az.card := by
    intro hle_w
    obtain ⟨i_bad, hi_bad⟩ := hbad_unique
    have hsub : (Finset.univ.filter fun i : Fin m => K.idx0 < i ∧ i ≤ r ∧ c ≤ K.w i) ⊆
        insert i_bad (Az.erase K.idx0) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_cases hcz : c ≤ zDag i
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨ne_of_gt hi.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2.1, hcz⟩⟩)
      · exact Finset.mem_insert.mpr (Or.inl (hi_bad i hi.1 (lt_of_le_of_lt hi.2.1 hr_lt_L) hi.2.2 hcz))
    have h1 := Finset.card_le_card hsub
    have h2 : (insert i_bad (Az.erase K.idx0)).card ≤ (Az.erase K.idx0).card + 1 := Finset.card_insert_le _ _
    rw [Finset.card_erase_add_one h0_mem_Az] at h2
    omega
  change Au.card ≤ Az.card
  -- Split on `r < p`, `p < r`, or `r = p`.
  rcases lt_trichotomy r K.p with hrp | rfl | hpr
  · -- Case 1: r < p. For all 0 < i ≤ r, bottom i = w i.
    apply hfrom_w
    refine Finset.card_le_card fun i hi => ?_
    simp only [Au, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hi0 : K.idx0 < i := lt_of_le_of_ne (K.idx0_le _) (fun heq => h0_not_Au (heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
    have hip : i < K.p := lt_of_le_of_lt hi.1 hrp
    have hiL : i ≠ K.idxLast := ne_of_lt (lt_of_le_of_lt hi.1 hr_lt_L)
    have hip1 : i ≠ K.idxP1 := ne_of_lt (lt_trans hip K.p_lt_idxP1)
    rw [K.bottom_other (ne_of_gt hi0) hiL (ne_of_lt hip) hip1] at hi
    exact ⟨hi0, hi.1, hi.2⟩
  · -- Case 2: r = p.
    by_cases hcb : c ≤ K.valB
    · -- Subcase 2a: c ≤ b, so BOTH bottom p = c ≥ c and w p = b ≥ c.
      apply hfrom_w
      refine Finset.card_le_card fun i hi => ?_
      simp only [Au, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hi0 : K.idx0 < i := lt_of_le_of_ne (K.idx0_le _) (fun heq => h0_not_Au (heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
      by_cases hip : i = K.p
      · subst hip; exact ⟨hi0, le_rfl, hcb⟩
      · have hiL : i ≠ K.idxLast := ne_of_lt (lt_of_le_of_lt hi.1 hr_lt_L)
        have hip1 : i ≠ K.idxP1 := ne_of_lt (lt_of_le_of_lt hi.1 K.p_lt_idxP1)
        rw [K.bottom_other (ne_of_gt hi0) hiL hip hip1] at hi
        exact ⟨hi0, hi.1, hi.2⟩
    · push Not at hcb
      by_cases hcc : c ≤ K.valC
      · -- Subcase 2b: b < c ≤ valC. Every 0 < i < p with c ≤ bottom i lies in setA, so zDag i = bottom i!
        have hsub : Au ⊆ insert K.p (Az.erase K.idx0) := by
          intro i hi
          simp only [Au, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          by_cases hip : i = K.p
          · exact Finset.mem_insert.mpr (Or.inl hip)
          · have hi0 : K.idx0 < i := lt_of_le_of_ne (K.idx0_le _) (fun heq => h0_not_Au (heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
            have hi_lt : i < K.p := lt_of_le_of_ne hi.1 hip
            have hiL : i ≠ K.idxLast := ne_of_lt (lt_of_le_of_lt hi.1 hr_lt_L)
            have hip1 : i ≠ K.idxP1 := ne_of_lt (lt_trans hi_lt K.p_lt_idxP1)
            rw [K.bottom_other (ne_of_gt hi0) hiL hip hip1] at hi
            have hiA : i ∈ K.setA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0, hi_lt, lt_of_lt_of_le hcb hi.2⟩
            have hwi_not_V : K.w i ∉ K.valSetV := fun hv =>
              (Finset.mem_sdiff.mp hv).2 (Finset.mem_image.mpr ⟨i, hiA, rfl⟩)
            have hzdi : zDag i = K.w i := by
              rw [hzDag_mid i (ne_of_gt hi0) hiL, Equiv.Perm.mul_apply, K.cycShift_not_mem _ hwi_not_V]
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨ne_of_gt hi0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1, hzdi ▸ hi.2⟩⟩)
        have h1 := Finset.card_le_card hsub
        have h2 : (insert K.p (Az.erase K.idx0)).card ≤ (Az.erase K.idx0).card + 1 := Finset.card_insert_le _ _
        rw [Finset.card_erase_add_one h0_mem_Az] at h2
        omega
      · -- Subcase 2c: valC < c. Then Au = ∅!
        push Not at hcc
        have hempty : Au = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi
          simp only [Au, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hi0 : K.idx0 < i := lt_of_le_of_ne (K.idx0_le _) (fun heq => h0_not_Au (heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
          by_cases hip : i = K.p
          · subst hip; rw [K.bottom_p] at hi; exact not_lt.mpr hi.2 hcc
          · have hi_lt : i < K.p := lt_of_le_of_ne hi.1 hip
            have hiL : i ≠ K.idxLast := ne_of_lt (lt_of_le_of_lt hi.1 hr_lt_L)
            have hip1 : i ≠ K.idxP1 := ne_of_lt (lt_trans hi_lt K.p_lt_idxP1)
            rw [K.bottom_other (ne_of_gt hi0) hiL hip hip1] at hi
            exact not_lt.mpr hi.2 (lt_trans (K.hA_lt i hi0 hi_lt) hcc)
        rw [hempty]; exact Nat.zero_le _
  · -- Case 3: p < r (hence idxP1 ≤ r). Swapping `p ↔ idxP1` maps Au into `{0 < i ≤ r | c ≤ w i}`!
    have hp1_le : K.idxP1 ≤ r := by
      have : K.p.1 < r.1 := hpr; show K.p.1 + 1 ≤ r.1; omega
    apply hfrom_w
    have hcard_eq : Au.card = (Finset.univ.filter fun i : Fin m => K.idx0 < i ∧ i ≤ r ∧ c ≤ K.w i).card := by
      refine Finset.card_bij (fun i _ => Equiv.swap K.p K.idxP1 i) ?_ (fun _ _ _ _ h => (Equiv.swap K.p K.idxP1).injective h) ?_
      · intro i hi
        simp only [Au, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hi0 : K.idx0 < i := lt_of_le_of_ne (K.idx0_le _) (fun heq => h0_not_Au (heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
        have hiL : i ≠ K.idxLast := ne_of_lt (lt_of_le_of_lt hi.1 hr_lt_L)
        by_cases hip : i = K.p
        · subst hip; rw [Equiv.swap_apply_left]; rw [K.bottom_p] at hi
          exact ⟨lt_trans K.idx0_lt_p K.p_lt_idxP1, hp1_le, hi.2⟩
        · by_cases hip1 : i = K.idxP1
          · subst hip1; rw [Equiv.swap_apply_right]; rw [K.bottom_idxP1] at hi
            exact ⟨K.idx0_lt_p, le_of_lt hpr, hi.2⟩
          · rw [Equiv.swap_apply_of_ne_of_ne hip hip1]
            rw [K.bottom_other (ne_of_gt hi0) hiL hip hip1] at hi
            exact ⟨hi0, hi.1, hi.2⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨Equiv.swap K.p K.idxP1 j, ?_, Equiv.swap_apply_self _ _ _⟩
        simp only [Au, Finset.mem_filter, Finset.mem_univ, true_and]
        have hjL : j ≠ K.idxLast := ne_of_lt (lt_of_le_of_lt hj.2.1 hr_lt_L)
        by_cases hjp : j = K.p
        · subst hjp; rw [Equiv.swap_apply_left, K.bottom_idxP1]; exact ⟨hp1_le, hj.2.2⟩
        · by_cases hjp1 : j = K.idxP1
          · subst hjp1; rw [Equiv.swap_apply_right, K.bottom_p]; exact ⟨le_of_lt hpr, hj.2.2⟩
          · rw [Equiv.swap_apply_of_ne_of_ne hjp hjp1,
              K.bottom_other (ne_of_gt hj.1) hjL hjp hjp1]
            exact ⟨hj.2.1, hj.2.2⟩
    exact le_of_eq hcard_eq

/-- Left witness chain `C_L : SaturatedChain K.bottom K.w` attaining `windowCount 0 (m - 2) C_L = m - 3 + |setA|`. -/
theorem exists_witness_CL :
    ∃ C : SaturatedChain K.bottom K.w, windowCount 0 (m - 2) C = m - 3 + K.setA.card := by
  let lastIdx : Fin K.valSetV.card := ⟨K.valSetV.card - 1, by have := K.card_valSetV_ge_two; omega⟩
  let zStar := K.cycShift lastIdx * K.w
  let zDag := zStar * Equiv.swap K.idx0 K.idxLast
  have hC1_ex : BruhatLe K.bottom zDag := bruhatLe_of_rankLe K.rankLe_bottom_zDag
  obtain ⟨C1⟩ := hC1_ex
  have hzStar_0 : zStar K.idx0 = K.idxLast := by
    rw [Equiv.Perm.mul_apply, K.w_idx0]
    exact K.cycShift_not_mem _ (fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl)
  have hzStar_L : zStar K.idxLast = ⟨m - 2, by have := K.hm; omega⟩ := by
    rw [Equiv.Perm.mul_apply, K.w_idxLast, ← K.enumV_zero, K.cycShift_enumV]
    simp [lastIdx, K.enumV_last]
  have hzDag_0 : zDag K.idx0 = ⟨m - 2, by have := K.hm; omega⟩ := by
    simp [zDag, Equiv.Perm.mul_apply, hzStar_L]
  have hzDag_L : zDag K.idxLast = K.idxLast := by
    simp [zDag, Equiv.Perm.mul_apply, hzStar_0]
  have hcov_mid : BruhatCoverStep zDag zStar K.idx0 K.idxLast := by
    refine ⟨K.idx0_lt_idxLast, ?_, ?_, ?_⟩
    · rw [hzDag_0, hzDag_L]; simp [idxLast, Fin.lt_def]; have := K.hm; omega
    · intro q _ _ ⟨h1, h2⟩
      rw [hzDag_0] at h1; rw [hzDag_L] at h2
      have h1' : m - 2 < (zDag q).1 := h1
      have h2' : (zDag q).1 < m - 1 := h2
      omega
    · simp [zDag, mul_assoc]
  let C2 : SaturatedChain zStar K.w := K.tailChain (K.valSetV.card - 1) (by have := K.card_valSetV_ge_two; omega)
  let CL : SaturatedChain K.bottom K.w := C1.append (.cons K.idx0 K.idxLast hcov_mid C2)
  refine ⟨CL, ?_⟩
  -- Every step of C1 fixes idxLast (since bottom idxLast = zDag idxLast = m - 1 is frozen!).
  have hC1_win : windowCount 0 (m - 2) C1 = C1.length := by
    have hfrozen : ∀ t : ℕ, chainAt C1 t K.idxLast = K.idxLast := fun t => by
      have ⟨h1, h2⟩ := rankLe_chainAt C1 t
      have hlg : leftGreaterCount K.bottom K.idxLast = leftGreaterCount zDag K.idxLast := by
        have h0 : ∀ x : Equiv.Perm (Fin m), x K.idxLast = K.idxLast → leftGreaterCount x K.idxLast = 0 := by
          intro x hx
          rw [leftGreaterCount, hx, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _ ⟨_, hgt⟩
          have h1 : m - 1 < (x i).1 := hgt; have h2 := (x i).2; omega
        rw [h0 K.bottom K.bottom_idxLast, h0 zDag hzDag_L]
      exact (frozen_entry_of_rankLe h1 h2 (K.bottom_idxLast.trans hzDag_L.symm) hlg).1.trans hzDag_L
    have hsL : C1.steps.countP (fun p => decide (p.2 = K.idxLast)) = 0 := by
      have himg : ((Finset.range (C1.length + 1)).image (fun t => chainAt C1 t K.idxLast)).card =
          C1.steps.countP (fun p => decide (p.2 = K.idxLast)) + 1 :=
        card_image_chainAt_idxLast (by have := K.hm; omega) C1
      have hsing : ((Finset.range (C1.length + 1)).image (fun t => chainAt C1 t K.idxLast)) = {K.idxLast} := by
        ext y
        simp only [Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨t, _, rfl⟩; exact hfrozen t
        · rintro rfl; exact ⟨0, by omega, hfrozen 0⟩
      rw [hsing, Finset.card_singleton] at himg
      omega
    rw [windowCount_eq_steps_countP, ← C1.length_steps]
    have hcount : C1.steps.countP (fun p => decide (0 ≤ p.1.1 ∧ p.2.1 ≤ m - 2)) =
        C1.steps.countP (fun p => !decide (p.2 = K.idxLast)) := by
      refine List.countP_congr fun p _ => ?_
      have h2 := p.2.2
      have := K.hm
      by_cases hEq : p.2 = K.idxLast
      · rw [hEq]; simp [idxLast]; omega
      · have hne : p.2.1 ≠ m - 1 := fun h => hEq (Fin.ext h)
        simp [hEq]; omega
    have hsum := countP_not_add_countP (fun p : Fin m × Fin m => decide (p.2 = K.idxLast)) C1.steps
    rw [hcount]; omega
  have hmid_win : windowCount 0 (m - 2) (SaturatedChain.cons K.idx0 K.idxLast hcov_mid C2) = 0 := by
    simp only [windowCount]
    rw [K.tailChain_windowCount_zero, add_zero]
    have hnot : ¬ (0 ≤ K.idx0.1 ∧ K.idxLast.1 ≤ m - 2) := by
      have := K.hm; simp [idxLast]; omega
    rw [ite_eq_right hnot]
  have hlen_CL : CL.length = 2 * m - 4 := by
    rw [CL.length_eq_invCount_sub, K.invCount_w_eq_bottom_add]; omega
  have hlen_split : CL.length = C1.length + (1 + C2.length) := by
    rw [← CL.length_steps, SaturatedChain.steps_append, List.length_append, C1.length_steps]
    simp only [SaturatedChain.steps, List.length_cons, SaturatedChain.length_steps]
    omega
  have hlen_C2 : C2.length = K.valSetV.card - 1 := K.tailChain_length _ _
  have hcardV := K.card_valSetV
  have hcardV2 := K.card_valSetV_ge_two
  rw [windowCount_append, hC1_win, hmid_win, add_zero]
  have := K.hm
  omega

/-- Reverse-complement dual of `Canonical4231 m`, swapping `setA` and `setB`. -/
def revConjDual : Canonical4231 m where
  hm := K.hm
  w := revConj K.w
  p := K.idxP1.rev
  hp_pos := by
    have := K.hp_lt; simp [idxP1, Fin.val_rev]; omega
  hp_lt := by
    have := K.hp_pos; have := K.hp_lt; simp [idxP1, Fin.val_rev]; omega
  hw0 := by
    simp only [revConj_apply]
    have h0 : (⟨0, by have := K.hm; omega⟩ : Fin m).rev = K.idxLast := Fin.ext (by simp [idxLast, Fin.val_rev])
    rw [h0, K.w_idxLast]; exact Fin.ext (by simp [idx0, Fin.val_rev])
  hwLast := by
    simp only [revConj_apply]
    have hL : (⟨m - 1, by have := K.hm; omega⟩ : Fin m).rev = K.idx0 :=
      Fin.ext (by simp [idx0, Fin.val_rev]; have := K.hm; omega)
    rw [hL, K.w_idx0]; exact Fin.ext (by simp [idxLast, Fin.val_rev]; have := K.hm; omega)
  hbc := by
    simp only [revConj_apply, Fin.rev_lt_rev, Fin.rev_rev]
    have hsucc : (⟨K.idxP1.rev.1 + 1, by have := K.hp_pos; have := K.hp_lt; simp [idxP1, Fin.val_rev]; omega⟩ : Fin m).rev = K.p :=
      Fin.ext (by have := K.hp_pos; have := K.hp_lt; simp [idxP1, Fin.val_rev]; omega)
    rw [hsucc]; exact K.hbc
  hA_lt := fun i hi0 hip => by
    simp only [revConj_apply, Fin.rev_lt_rev]
    have hsucc : (⟨K.idxP1.rev.1 + 1, by have := K.hp_pos; have := K.hp_lt; simp [idxP1, Fin.val_rev]; omega⟩ : Fin m).rev = K.p :=
      Fin.ext (by have := K.hp_pos; have := K.hp_lt; simp [idxP1, Fin.val_rev]; omega)
    rw [hsucc]
    apply K.hB_gt i.rev
    · simp only [Fin.val_rev, idxP1] at hip ⊢; have := K.hp_lt; omega
    · simp only [Fin.val_rev]; omega
  hB_gt := fun j hjp hjL => by
    simp only [revConj_apply, Fin.rev_lt_rev, Fin.rev_rev]
    apply K.hA_lt j.rev
    · simp only [Fin.val_rev]; omega
    · simp only [Fin.val_rev, idxP1] at hjp ⊢; have := K.hp_lt; omega

lemma revConjDual_bottom : K.revConjDual.bottom = revConj K.bottom := by
  apply Equiv.ext; intro i
  have hrev_idx0 : K.idx0.rev = K.idxLast := Fin.ext (by simp [idx0, idxLast, Fin.val_rev])
  have hrev_idxLast : K.idxLast.rev = K.idx0 :=
    Fin.ext (by simp [idx0, idxLast, Fin.val_rev]; have := K.hm; omega)
  have hrev_p1 : K.revConjDual.idxP1 = K.p.rev :=
    Fin.ext (by have := K.hp_pos; have := K.hp_lt; simp [idxP1, revConjDual, Fin.val_rev]; omega)
  have h0_dual : K.revConjDual.idx0 = K.idxLast.rev :=
    Fin.ext (by simp [idx0, idxLast, Fin.val_rev]; have := K.hm; omega)
  have hL_dual : K.revConjDual.idxLast = K.idx0.rev :=
    Fin.ext (by simp [idx0, idxLast, Fin.val_rev])
  have hswap_rev : ∀ (x y : Fin m) (z : Fin m), (Equiv.swap x.rev y.rev z).rev = Equiv.swap x y z.rev := by
    intro x y z
    by_cases h1 : z = x.rev
    · subst h1; simp
    · by_cases h2 : z = y.rev
      · subst h2; simp
      · have h1' : z.rev ≠ x := fun h => h1 (by simpa using congrArg Fin.rev h)
        have h2' : z.rev ≠ y := fun h => h2 (by simpa using congrArg Fin.rev h)
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2']
  change K.revConjDual.w (Equiv.swap K.revConjDual.idx0 K.revConjDual.idxLast
      (Equiv.swap K.revConjDual.p K.revConjDual.idxP1 i)) =
    (K.w (Equiv.swap K.idx0 K.idxLast (Equiv.swap K.p K.idxP1 i.rev))).rev
  rw [h0_dual, hL_dual, hrev_p1]
  change (K.w (Equiv.swap K.idxLast.rev K.idx0.rev (Equiv.swap K.idxP1.rev K.p.rev i)).rev).rev = _
  rw [hswap_rev K.idxLast K.idx0, hswap_rev K.idxP1 K.p, Equiv.swap_comm K.idxLast K.idx0,
    Equiv.swap_comm K.idxP1 K.p]

lemma card_revConjDual_setA : K.revConjDual.setA.card = K.setB.card := by
  refine Finset.card_bij (fun i _ => i.rev) ?_ (fun _ _ _ _ h => Fin.rev_injective h) ?_
  · intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    simp only [setB, Finset.mem_filter, Finset.mem_univ, true_and]
    have hvalB : K.revConjDual.valB = K.valC.rev := by
      simp [valB, valC, revConjDual, revConj_apply]
    have hgt : K.valC.rev < (K.w i.rev).rev := by
      rw [← hvalB]
      exact hi'.2.2
    have hlt : K.w i.rev < K.valC := Fin.rev_lt_rev.mp hgt
    have hp : i.1 < m - (K.p.1 + 1 + 1) := by simpa [revConjDual, idxP1, Fin.val_rev] using hi'.2.1
    refine ⟨by simp [Fin.val_rev]; have := K.hp_lt; omega, by simp [Fin.val_rev]; omega, hlt⟩
  · intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    refine ⟨j.rev, ?_, Fin.rev_rev j⟩
    simp only [setA, Finset.mem_filter, Finset.mem_univ, true_and]
    have hvalB : K.revConjDual.valB = K.valC.rev := by
      simp [valB, valC, revConjDual, revConj_apply]
    refine ⟨by simp [Fin.val_rev]; omega,
      by simp [revConjDual, idxP1, Fin.val_rev]; have := K.hp_lt; omega, ?_⟩
    rw [hvalB]
    simp only [revConjDual, revConj_apply, Fin.rev_rev, Fin.rev_lt_rev]
    exact hj'.2.2

/-- Right witness chain `C_R : SaturatedChain K.bottom K.w` attaining `windowCount 1 (m - 1) C_R = m - 3 + |setB|`. -/
theorem exists_witness_CR :
    ∃ C : SaturatedChain K.bottom K.w, windowCount 1 (m - 1) C = m - 3 + K.setB.card := by
  obtain ⟨C', hC'⟩ := K.revConjDual.exists_witness_CL
  let C_raw : SaturatedChain (revConj K.revConjDual.bottom) (revConj K.revConjDual.w) := C'.revConj
  have hbot : revConj K.revConjDual.bottom = K.bottom := by
    rw [K.revConjDual_bottom, revConj_revConj]
  have htop : revConj K.revConjDual.w = K.w := revConj_revConj K.w
  let CR : SaturatedChain K.bottom K.w := C_raw.cast hbot htop
  refine ⟨CR, ?_⟩
  rw [windowCount_eq_steps_countP, SaturatedChain.steps_cast, SaturatedChain.steps_revConj,
    List.countP_map]
  rw [windowCount_eq_steps_countP, K.card_revConjDual_setA] at hC'
  rw [← hC']
  refine List.countP_congr fun p _ => ?_
  simp only [Function.comp_apply, Fin.val_rev, decide_eq_true_eq]
  have h1 := p.1.2
  have h2 := p.2.2
  have := K.hm
  omega

/-- **Canonical `4231` Non-SCNP Theorem**: every canonical `4231` Bruhat interval fails SCNP. -/
theorem not_hasSCNP : ¬ HasSCNP K.bottom K.w := by
  obtain ⟨CL, hCL⟩ := K.exists_witness_CL
  obtain ⟨CR, hCR⟩ := K.exists_witness_CR
  refine not_hasSCNP_of_two_windows 0 (m - 2) 1 (m - 1) CL CR fun C => ?_
  have hlb := K.two_window_lower_bound C
  have := K.hm
  omega

lemma bruhatLe_bottom : BruhatLe K.bottom K.w := by
  obtain ⟨CL, _⟩ := K.exists_witness_CL
  exact ⟨CL⟩

end Canonical4231

end WitnessChains

section MainTheorems

/-- **4231 half of An–Tung–Zhang Conjecture 6.2, "if" direction** (labelled (b) in Shah
`arXiv:2611.37903v1`, Conjecture 1.1; Conjecture 5.2 in `arXiv:2411.16654v1`):
For every `n : ℕ` and every permutation `w ∈ S_n` containing the pattern `4231`, there exists
`u ≤ w` in strong Bruhat order such that `D_u^w` does not have a single-chain Newton polytope. -/
theorem exists_not_hasSCNP_of_contains_4231 {n : ℕ} {w : Equiv.Perm (Fin n)}
    (h4231 : ContainsPattern w pattern4231) :
    ∃ u : Equiv.Perm (Fin n), BruhatLe u w ∧ ¬ HasSCNP u w := by
  obtain ⟨i₁₀, i₂₀, i₃₀, i₄₀, h12₀, h23₀, h34₀, h42₀, h23v₀, h31₀⟩ :=
    containsPattern_4231_iff.mp h4231
  -- Set of all valid 4231 occurrences (i₁, i₂, i₃, i₄).
  let Q : Finset (Fin n × Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun t =>
      t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2 ∧
      w t.2.2.2 < w t.2.1 ∧ w t.2.1 < w t.2.2.1 ∧ w t.2.2.1 < w t.1
  have hQne : Q.Nonempty := ⟨(i₁₀, i₂₀, i₃₀, i₄₀),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12₀, h23₀, h34₀, h42₀, h23v₀, h31₀⟩⟩
  let score : Fin n × Fin n × Fin n × Fin n → ℕ :=
    fun t => (t.2.2.2.1 - t.1.1) * n + (t.2.2.1.1 - t.2.1.1)
  obtain ⟨⟨i₁, i₂, i₃, i₄⟩, hmin_mem, hmin⟩ := Finset.exists_min_image Q score hQne
  rcases (Finset.mem_filter.mp hmin_mem).2 with ⟨h12, h23, h34, h42, h23v, h31⟩
  have h13 : i₁ < i₃ := lt_trans h12 h23
  have h14 : i₁ < i₄ := lt_trans h13 h34
  have h24 : i₂ < i₄ := lt_trans h23 h34
  have h43 : w i₄ < w i₃ := lt_trans h42 h23v
  have h41 : w i₄ < w i₁ := lt_trans h43 h31
  have h21 : w i₂ < w i₁ := lt_trans h23v h31
  -- Minimality properties on the three open intervals (i₁, i₂), (i₂, i₃), (i₃, i₄).
  have hA_min : ∀ q : Fin n, i₁ < q → q < i₂ → w q < w i₃ := by
    intro q h1q hq2
    by_contra hle; push Not at hle
    have hgt : w i₃ < w q := lt_of_le_of_ne hle (fun heq => (ne_of_lt (lt_trans hq2 h23)) (w.injective heq.symm))
    have hq_mem : (q, i₂, i₃, i₄) ∈ Q :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq2, h23, h34, h42, h23v, hgt⟩
    have hsc := hmin (q, i₂, i₃, i₄) hq_mem
    have h1 : i₁.1 < q.1 := h1q
    have h2 : q.1 < i₄.1 := lt_trans hq2 h24
    have h3 : i₃.1 < n := i₃.2
    simp only [score] at hsc
    have : (i₄.1 - q.1) * n + (i₃.1 - i₂.1) < (i₄.1 - i₁.1) * n + (i₃.1 - i₂.1) := by
      have hsub : i₄.1 - q.1 < i₄.1 - i₁.1 := by omega
      have hmul := Nat.mul_lt_mul_of_pos_right hsub (by omega : 0 < n)
      omega
    omega
  have hB_min : ∀ q : Fin n, i₃ < q → q < i₄ → w i₂ < w q := by
    intro q h3q hq4
    by_contra hle; push Not at hle
    have hlt : w q < w i₂ := lt_of_le_of_ne hle (fun heq => (ne_of_gt (lt_trans h23 h3q)) (w.injective heq))
    have hq_mem : (i₁, i₂, i₃, q) ∈ Q :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12, h23, h3q, hlt, h23v, h31⟩
    have hsc := hmin (i₁, i₂, i₃, q) hq_mem
    have h1 : i₁.1 < q.1 := lt_trans h13 h3q
    have h2 : q.1 < i₄.1 := hq4
    have h3 : i₃.1 < n := i₃.2
    simp only [score] at hsc
    have : (q.1 - i₁.1) * n + (i₃.1 - i₂.1) < (i₄.1 - i₁.1) * n + (i₃.1 - i₂.1) := by
      have hsub : q.1 - i₁.1 < i₄.1 - i₁.1 := by omega
      have hmul := Nat.mul_lt_mul_of_pos_right hsub (by omega : 0 < n)
      omega
    omega
  have hmid_empty : ∀ q : Fin n, i₂ < q → q < i₃ → ¬ (w i₄ ≤ w q ∧ w q ≤ w i₁) := by
    intro q h2q hq3 ⟨h4q, hq1⟩
    have h4q' : w i₄ < w q := lt_of_le_of_ne h4q (fun heq => (ne_of_lt (lt_trans hq3 h34)) (w.injective heq.symm))
    have hq1' : w q < w i₁ := lt_of_le_of_ne hq1 (fun heq => (ne_of_gt (lt_trans h12 h2q)) (w.injective heq))
    by_cases hqc : w q < w i₃
    · have hq_mem : (i₁, q, i₃, i₄) ∈ Q :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans h12 h2q, hq3, h34, h4q', hqc, h31⟩
      have hsc := hmin (i₁, q, i₃, i₄) hq_mem
      have h1 : i₂.1 < q.1 := h2q
      have h2 : q.1 < i₃.1 := hq3
      simp only [score] at hsc
      omega
    · push Not at hqc
      have hbq : w i₂ < w q := lt_of_lt_of_le h23v hqc
      have hq_mem : (i₁, i₂, q, i₄) ∈ Q :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12, h2q, lt_trans hq3 h34, h42, hbq, hq1'⟩
      have hsc := hmin (i₁, i₂, q, i₄) hq_mem
      have h1 : i₂.1 < q.1 := h2q
      have h2 : q.1 < i₃.1 := hq3
      simp only [score] at hsc
      omega
  -- Define the witness bottom `u` and active box `R`.
  let u : Equiv.Perm (Fin n) := w * Equiv.swap i₁ i₄ * Equiv.swap i₂ i₃
  let R : Finset (Fin n) := Finset.univ.filter fun q : Fin n =>
    i₁ ≤ q ∧ q ≤ i₄ ∧ w i₄ ≤ w q ∧ w q ≤ w i₁
  have hi1_R : i₁ ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, le_of_lt h14, le_of_lt h41, le_rfl⟩
  have hi2_R : i₂ ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt h12, le_of_lt h24, le_of_lt h42, le_of_lt h21⟩
  have hi3_R : i₃ ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt h13, le_of_lt h34, le_of_lt h43, le_of_lt h31⟩
  have hi4_R : i₄ ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt h14, le_rfl, le_rfl, le_of_lt h41⟩
  have hm_ge4 : 4 ≤ R.card := by
    have hsub : ({i₁, i₂, i₃, i₄} : Finset (Fin n)) ⊆ R := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have h4 : ({i₁, i₂, i₃, i₄} : Finset (Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [ne_of_lt h34]
      · simp [ne_of_lt h23, ne_of_lt h24]
      · simp [ne_of_lt h12, ne_of_lt h13, ne_of_lt h14]
    exact h4 ▸ Finset.card_le_card hsub
  let m := R.card
  let ePos : Fin m ↪o Fin n := R.orderEmbOfFin rfl
  let eVal : Fin m ↪o Fin n := (R.image w).orderEmbOfFin (Finset.card_image_of_injective R w.injective)
  have hePos_range : Set.range ePos = (R : Set (Fin n)) := Finset.range_orderEmbOfFin R rfl
  have heVal_range : Set.range eVal = ((R.image w : Finset (Fin n)) : Set (Fin n)) :=
    Finset.range_orderEmbOfFin (R.image w) _
  -- Endpoints of ePos and eVal.
  have hePos_0 : ePos ⟨0, by omega⟩ = i₁ := by
    have hmem : i₁ ∈ Set.range ePos := by rw [hePos_range]; exact hi1_R
    rcases hmem with ⟨k, hk⟩
    have hle1 : ePos ⟨0, by omega⟩ ≤ i₁ := (ePos.monotone (Nat.zero_le k.1)).trans_eq hk
    have hle2 : i₁ ≤ ePos ⟨0, by omega⟩ := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem R rfl _)).2.1
    exact le_antisymm hle1 hle2
  have hePos_last : ePos ⟨m - 1, by omega⟩ = i₄ := by
    have hmem : i₄ ∈ Set.range ePos := by rw [hePos_range]; exact hi4_R
    rcases hmem with ⟨k, hk⟩
    have hle1 : i₄ ≤ ePos ⟨m - 1, by omega⟩ :=
      hk.symm.trans_le (ePos.monotone (show k.1 ≤ m - 1 by have := k.2; omega))
    have hle2 : ePos ⟨m - 1, by omega⟩ ≤ i₄ := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem R rfl _)).2.2.1
    exact le_antisymm hle2 hle1
  have heVal_0 : eVal ⟨0, by omega⟩ = w i₄ := by
    have hmem : w i₄ ∈ Set.range eVal := by rw [heVal_range]; exact Finset.mem_image.mpr ⟨i₄, hi4_R, rfl⟩
    rcases hmem with ⟨k, hk⟩
    have hle1 : eVal ⟨0, by omega⟩ ≤ w i₄ := by rw [← hk]; exact eVal.monotone (Nat.zero_le k.1)
    have hmem0 : eVal ⟨0, by omega⟩ ∈ R.image w := Finset.orderEmbOfFin_mem (R.image w) _ _
    rcases Finset.mem_image.mp hmem0 with ⟨q, hqR, hqeq⟩
    have hle2 : w i₄ ≤ eVal ⟨0, by omega⟩ := hqeq ▸ (Finset.mem_filter.mp hqR).2.2.2.1
    exact le_antisymm hle1 hle2
  have heVal_last : eVal ⟨m - 1, by omega⟩ = w i₁ := by
    have hmem : w i₁ ∈ Set.range eVal := by rw [heVal_range]; exact Finset.mem_image.mpr ⟨i₁, hi1_R, rfl⟩
    rcases hmem with ⟨k, hk⟩
    have hle1 : w i₁ ≤ eVal ⟨m - 1, by omega⟩ := by
      rw [← hk]; exact eVal.monotone (show k.1 ≤ m - 1 by have := k.2; omega)
    have hmemL : eVal ⟨m - 1, by omega⟩ ∈ R.image w := Finset.orderEmbOfFin_mem (R.image w) _ _
    rcases Finset.mem_image.mp hmemL with ⟨q, hqR, hqeq⟩
    have hle2 : eVal ⟨m - 1, by omega⟩ ≤ w i₁ := hqeq ▸ (Finset.mem_filter.mp hqR).2.2.2.2
    exact le_antisymm hle2 hle1
  -- Locate i₂ and i₃ in `Fin m` and show they are adjacent (`p` and `p + 1`)!
  have hi2_mem : i₂ ∈ Set.range ePos := by rw [hePos_range]; exact hi2_R
  have hi3_mem : i₃ ∈ Set.range ePos := by rw [hePos_range]; exact hi3_R
  obtain ⟨p, hp_eq⟩ := hi2_mem
  obtain ⟨p1, hp1_eq⟩ := hi3_mem
  have hp_pos : 0 < p.1 := by
    have hlt : ePos ⟨0, by omega⟩ < ePos p := by rw [hePos_0, hp_eq]; exact h12
    exact ePos.lt_iff_lt.mp hlt
  have hp1_lt_last : p1.1 < m - 1 := by
    have hlt : ePos p1 < ePos ⟨m - 1, by omega⟩ := by rw [hp1_eq, hePos_last]; exact h34
    exact ePos.lt_iff_lt.mp hlt
  have hp_lt_p1 : p.1 < p1.1 := ePos.lt_iff_lt.mp (by rw [hp_eq, hp1_eq]; exact h23)
  have hp1_eq_succ : p1.1 = p.1 + 1 := by
    by_contra hne
    have hgap : p.1 + 1 < p1.1 := by omega
    let mid : Fin m := ⟨p.1 + 1, by omega⟩
    have h2m : i₂ < ePos mid := by rw [← hp_eq]; exact ePos.lt_iff_lt.mpr (by simp [mid, Fin.lt_def])
    have hm3 : ePos mid < i₃ := by rw [← hp1_eq]; exact ePos.lt_iff_lt.mpr (by simp [mid, Fin.lt_def]; omega)
    have hmidR := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem R rfl mid)).2
    exact hmid_empty (ePos mid) h2m hm3 ⟨hmidR.2.2.1, hmidR.2.2.2⟩
  have hp_lt : p.1 + 2 < m := by omega
  -- Standardize `w` on `R` to `w' : Equiv.Perm (Fin m)`.
  have hmem_val : ∀ i : Fin m, ∃ k : Fin m, eVal k = w (ePos i) := fun i => by
    have : w (ePos i) ∈ Set.range eVal := by
      rw [heVal_range]; exact Finset.mem_image.mpr ⟨ePos i, Finset.orderEmbOfFin_mem R rfl i, rfl⟩
    exact this
  have hmem_pos : ∀ k : Fin m, ∃ i : Fin m, ePos i = w.symm (eVal k) := fun k => by
    have hk : eVal k ∈ R.image w := Finset.orderEmbOfFin_mem (R.image w) _ k
    rcases Finset.mem_image.mp hk with ⟨q, hqR, hqeq⟩
    have hq_range : q ∈ Set.range ePos := by rw [hePos_range]; exact hqR
    rcases hq_range with ⟨i, hi⟩
    refine ⟨i, hi.trans (w.injective (by rw [hqeq, Equiv.apply_symm_apply]))⟩
  let w' : Equiv.Perm (Fin m) :=
    { toFun := fun i => (hmem_val i).choose
      invFun := fun k => (hmem_pos k).choose
      left_inv := fun i => ePos.injective (by
        rw [(hmem_pos _).choose_spec, (hmem_val i).choose_spec, Equiv.symm_apply_apply])
      right_inv := fun k => eVal.injective (by
        rw [(hmem_val _).choose_spec, (hmem_pos k).choose_spec, Equiv.apply_symm_apply]) }
  have hw'_spec : ∀ i : Fin m, eVal (w' i) = w (ePos i) := fun i => (hmem_val i).choose_spec
  -- Build `Canonical4231 m`.
  have hp1_fin : p1 = ⟨p.1 + 1, by omega⟩ := Fin.ext hp1_eq_succ
  let K : Canonical4231 m :=
    { hm := hm_ge4
      w := w'
      p := p
      hp_pos := hp_pos
      hp_lt := hp_lt
      hw0 := eVal.injective (by rw [hw'_spec, hePos_0, heVal_last])
      hwLast := eVal.injective (by rw [hw'_spec, hePos_last, heVal_0])
      hbc := eVal.lt_iff_lt.mp (by rw [hw'_spec, hw'_spec, hp_eq, ← hp1_fin, hp1_eq]; exact h23v)
      hA_lt := fun i hi0 hip => eVal.lt_iff_lt.mp (by
        rw [hw'_spec, hw'_spec, ← hp1_fin, hp1_eq]
        exact hA_min (ePos i) (by rw [← hePos_0]; exact ePos.lt_iff_lt.mpr hi0)
          (by rw [← hp_eq]; exact ePos.lt_iff_lt.mpr hip))
      hB_gt := fun j hjp hjL => eVal.lt_iff_lt.mp (by
        rw [hw'_spec, hw'_spec, hp_eq]
        exact hB_min (ePos j)
          (by rw [← hp1_eq, hp1_fin]; exact ePos.lt_iff_lt.mpr hjp)
          (by rw [← hePos_last]; exact ePos.lt_iff_lt.mpr hjL)) }
  -- Build `FrozenData u w K.bottom K.w`.
  have hD : FrozenData u w K.bottom K.w :=
    { ePos := ePos
      eVal := eVal
      hu_active := fun i => by
        have hswap : ∀ (x y z : Fin m),
            Equiv.swap (ePos x) (ePos y) (ePos z) = ePos (Equiv.swap x y z) := fun x y z => by
          by_cases h1 : z = x
          · subst h1; simp
          · by_cases h2 : z = y
            · subst h2; simp
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
                Equiv.swap_apply_of_ne_of_ne (fun h => h1 (ePos.injective h))
                  (fun h => h2 (ePos.injective h))]
        have hsw14 : Equiv.swap i₁ i₄ = Equiv.swap (ePos ⟨0, by omega⟩) (ePos ⟨m - 1, by omega⟩) :=
          congrArg₂ Equiv.swap hePos_0.symm hePos_last.symm
        have hsw23 : Equiv.swap i₂ i₃ = Equiv.swap (ePos p) (ePos ⟨p.1 + 1, by omega⟩) :=
          congrArg₂ Equiv.swap hp_eq.symm (hp1_fin ▸ hp1_eq.symm)
        have hstep : w (Equiv.swap i₁ i₄ (Equiv.swap i₂ i₃ (ePos i))) =
            eVal (w' (Equiv.swap ⟨0, by omega⟩ ⟨m - 1, by omega⟩
              (Equiv.swap p ⟨p.1 + 1, by omega⟩ i))) := by
          rw [hsw14, hsw23, hswap p ⟨p.1 + 1, by omega⟩ i, hswap ⟨0, by omega⟩ ⟨m - 1, by omega⟩ _,
            ← hw'_spec]
        exact hstep
      hw_active := fun i => (hw'_spec i).symm
      hfrozen_val := fun q hq => by
        have hqR : q ∉ R := fun h => hq (hePos_range.symm ▸ h)
        have h1 : q ≠ i₁ := fun h => hqR (h ▸ hi1_R)
        have h2 : q ≠ i₂ := fun h => hqR (h ▸ hi2_R)
        have h3 : q ≠ i₃ := fun h => hqR (h ▸ hi3_R)
        have h4 : q ≠ i₄ := fun h => hqR (h ▸ hi4_R)
        simp [u, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h2 h3,
          Equiv.swap_apply_of_ne_of_ne h1 h4]
      hfrozen_lg := fun q hq => by
        have hqR : q ∉ R := fun h => hq (hePos_range.symm ▸ h)
        have h1 : q ≠ i₁ := fun h => hqR (h ▸ hi1_R)
        have h2 : q ≠ i₂ := fun h => hqR (h ▸ hi2_R)
        have h3 : q ≠ i₃ := fun h => hqR (h ▸ hi3_R)
        have h4 : q ≠ i₄ := fun h => hqR (h ▸ hi4_R)
        have huq : u q = w q := by
          simp [u, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h2 h3,
            Equiv.swap_apply_of_ne_of_ne h1 h4]
        rw [leftGreaterCount, leftGreaterCount, huq]
        by_cases hq1 : q < i₁
        · congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hiq : i < q
          · have hi1 : i ≠ i₁ := ne_of_lt (lt_trans hiq hq1)
            have hi2 : i ≠ i₂ := ne_of_lt (lt_trans (lt_trans hiq hq1) h12)
            have hi3 : i ≠ i₃ := ne_of_lt (lt_trans (lt_trans hiq hq1) h13)
            have hi4 : i ≠ i₄ := ne_of_lt (lt_trans (lt_trans hiq hq1) h14)
            simp [hiq, u, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi2 hi3,
              Equiv.swap_apply_of_ne_of_ne hi1 hi4]
          · simp [hiq]
        · push Not at hq1
          by_cases h4q : i₄ < q
          · -- All four swapped positions are `< q`, so `swap i₁ i₄ * swap i₂ i₃` bijects `{i < q}`!
            let τ : Equiv.Perm (Fin n) := Equiv.swap i₁ i₄ * Equiv.swap i₂ i₃
            have hτ_lt : ∀ i : Fin n, i < q → τ i < q := fun i hiq => by
              simp only [τ, Equiv.Perm.mul_apply]
              by_cases hia : i = i₂
              · subst hia; rw [Equiv.swap_apply_left,
                  Equiv.swap_apply_of_ne_of_ne (ne_of_gt h13) (ne_of_lt h34)]; exact lt_trans h34 h4q
              · by_cases hib : i = i₃
                · subst hib; rw [Equiv.swap_apply_right,
                    Equiv.swap_apply_of_ne_of_ne (ne_of_gt h12) (ne_of_lt h24)]; exact lt_trans h24 h4q
                · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
                  by_cases hic : i = i₁
                  · subst hic; rw [Equiv.swap_apply_left]; exact h4q
                  · by_cases hid : i = i₄
                    · subst hid; rw [Equiv.swap_apply_right]; exact lt_trans h14 h4q
                    · rw [Equiv.swap_apply_of_ne_of_ne hic hid]; exact hiq
            have hτ_invol : ∀ i : Fin n, τ (τ i) = i := fun i => by
              have hcomm : Equiv.swap i₁ i₄ * Equiv.swap i₂ i₃ = Equiv.swap i₂ i₃ * Equiv.swap i₁ i₄ := by
                apply Equiv.ext; intro x
                simp only [Equiv.Perm.mul_apply]
                by_cases hx1 : x = i₁
                · rw [hx1, Equiv.swap_apply_left,
                    Equiv.swap_apply_of_ne_of_ne (ne_of_lt h12) (ne_of_lt h13),
                    Equiv.swap_apply_left,
                    Equiv.swap_apply_of_ne_of_ne (ne_of_gt h24) (ne_of_gt h34)]
                · by_cases hx4 : x = i₄
                  · rw [hx4, Equiv.swap_apply_right,
                      Equiv.swap_apply_of_ne_of_ne (ne_of_gt h24) (ne_of_gt h34),
                      Equiv.swap_apply_right,
                      Equiv.swap_apply_of_ne_of_ne (ne_of_lt h12) (ne_of_lt h13)]
                  · by_cases hx2 : x = i₂
                    · rw [hx2, Equiv.swap_apply_left,
                        Equiv.swap_apply_of_ne_of_ne (ne_of_gt h13) (ne_of_lt h34),
                        Equiv.swap_apply_of_ne_of_ne (ne_of_gt h12) (ne_of_lt h24),
                        Equiv.swap_apply_left]
                    · by_cases hx3 : x = i₃
                      · rw [hx3, Equiv.swap_apply_right,
                          Equiv.swap_apply_of_ne_of_ne (ne_of_gt h12) (ne_of_lt h24),
                          Equiv.swap_apply_of_ne_of_ne (ne_of_gt h13) (ne_of_lt h34),
                          Equiv.swap_apply_right]
                      · simp [Equiv.swap_apply_of_ne_of_ne hx1 hx4, Equiv.swap_apply_of_ne_of_ne hx2 hx3]
              have hsq : τ * τ = 1 := by
                calc τ * τ = Equiv.swap i₁ i₄ * (Equiv.swap i₂ i₃ * Equiv.swap i₁ i₄) * Equiv.swap i₂ i₃ := by
                      simp [τ, mul_assoc]
                  _ = Equiv.swap i₁ i₄ * (Equiv.swap i₁ i₄ * Equiv.swap i₂ i₃) * Equiv.swap i₂ i₃ := by
                      rw [← hcomm]
                  _ = (Equiv.swap i₁ i₄ * Equiv.swap i₁ i₄) * (Equiv.swap i₂ i₃ * Equiv.swap i₂ i₃) := by
                      simp
                  _ = 1 := by simp
              simpa [Equiv.Perm.mul_apply] using congrArg (fun g : Equiv.Perm (Fin n) => g i) hsq
            refine Finset.card_bij (fun i _ => τ i) ?_ (fun _ _ _ _ h => τ.injective h) ?_
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact ⟨hτ_lt i hi.1, by simpa [u, τ, Equiv.Perm.mul_apply] using hi.2⟩
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              refine ⟨τ j, ?_, hτ_invol j⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨hτ_lt j hj.1, ?_⟩
              have hu_eq : u (τ j) = w j := by
                change w (τ (τ j)) = w j; rw [hτ_invol]
              rw [hu_eq]; exact hj.2
          · -- Interior `i₁ ≤ q ≤ i₄`, so `q ∉ R` forces `w q < w i₄ ∨ w i₁ < w q`!
            push Not at h4q
            have hval_out : w q < w i₄ ∨ w i₁ < w q := by
              by_contra hnot
              push Not at hnot
              exact hqR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1, h4q, hnot.1, hnot.2⟩)
            congr 1; ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hiff_val : w q < u i ↔ w q < w i := by
              by_cases hi1 : i = i₁
              · rw [hi1]
                have hui : u i₁ = w i₄ := by
                  simp only [u, Equiv.Perm.mul_apply,
                    Equiv.swap_apply_of_ne_of_ne (ne_of_lt h12) (ne_of_lt h13), Equiv.swap_apply_left]
                rw [hui]
                rcases hval_out with hlt | hgt
                · simp [hlt, lt_trans hlt h41]
                · simp [not_lt.mpr (le_of_lt (lt_trans h41 hgt)), not_lt.mpr (le_of_lt hgt)]
              · by_cases hi4 : i = i₄
                · rw [hi4]
                  have hui : u i₄ = w i₁ := by
                    simp only [u, Equiv.Perm.mul_apply,
                      Equiv.swap_apply_of_ne_of_ne (ne_of_gt h24) (ne_of_gt h34), Equiv.swap_apply_right]
                  rw [hui]
                  rcases hval_out with hlt | hgt
                  · simp [hlt, lt_trans hlt h41]
                  · simp [not_lt.mpr (le_of_lt (lt_trans h41 hgt)), not_lt.mpr (le_of_lt hgt)]
                · by_cases hi2 : i = i₂
                  · rw [hi2]
                    have hui : u i₂ = w i₃ := by
                      simp only [u, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
                        Equiv.swap_apply_of_ne_of_ne (ne_of_gt h13) (ne_of_lt h34)]
                    rw [hui]
                    rcases hval_out with hlt | hgt
                    · simp [lt_trans hlt h43, lt_trans hlt h42]
                    · simp [not_lt.mpr (le_of_lt (lt_trans h31 hgt)), not_lt.mpr (le_of_lt (lt_trans h21 hgt))]
                  · by_cases hi3 : i = i₃
                    · rw [hi3]
                      have hui : u i₃ = w i₂ := by
                        simp only [u, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
                          Equiv.swap_apply_of_ne_of_ne (ne_of_gt h12) (ne_of_lt h24)]
                      rw [hui]
                      rcases hval_out with hlt | hgt
                      · simp [lt_trans hlt h42, lt_trans hlt h43]
                      · simp [not_lt.mpr (le_of_lt (lt_trans h21 hgt)), not_lt.mpr (le_of_lt (lt_trans h31 hgt))]
                    · have hui : u i = w i := by
                        simp only [u, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi2 hi3,
                          Equiv.swap_apply_of_ne_of_ne hi1 hi4]
                      rw [hui]
            simp [hiff_val] }
  exact ⟨u, ⟨hD.chainFromReduced K.bruhatLe_bottom.some⟩, hD.not_hasSCNP K.not_hasSCNP⟩

/-- **1324 half of An–Tung–Zhang Conjecture 6.2, "if" direction** (labelled (a) in Shah
`arXiv:2611.37903v1`, Conjecture 1.1; Conjecture 5.2 in `arXiv:2411.16654v1`):
For every `n : ℕ` and every permutation `u ∈ S_n` containing the pattern `1324`, there exists
`w ≥ u` in strong Bruhat order such that `D_u^w` does not have a single-chain Newton polytope. -/
theorem exists_not_hasSCNP_of_contains_1324 {n : ℕ} {u : Equiv.Perm (Fin n)}
    (h1324 : ContainsPattern u pattern1324) :
    ∃ w : Equiv.Perm (Fin n), BruhatLe u w ∧ ¬ HasSCNP u w := by
  have h4231 : ContainsPattern (revLeft u) pattern4231 := by
    rw [← revLeft_revLeft pattern4231, revLeft_pattern4231]
    exact containsPattern_revLeft_iff.mpr h1324
  obtain ⟨v, hv_le, hv_not⟩ := exists_not_hasSCNP_of_contains_4231 h4231
  refine ⟨revLeft v, ?_, ?_⟩
  · exact bruhatLe_revLeft_iff.mp (by rwa [revLeft_revLeft])
  · intro hscnp
    exact hv_not (by simpa [revLeft_revLeft] using hasSCNP_revLeft_iff.mpr hscnp)

/-- Direct corollary under the monomial-support equality definition `HasSupportSCNP`
(An–Tung–Zhang Def. 3.1; Shah Def. 1.3) for `4231`. -/
theorem exists_not_hasSupportSCNP_of_contains_4231 {n : ℕ} {w : Equiv.Perm (Fin n)}
    (h4231 : ContainsPattern w pattern4231) :
    ∃ u : Equiv.Perm (Fin n), BruhatLe u w ∧ ¬ HasSupportSCNP u w := by
  obtain ⟨u, hle, hnot⟩ := exists_not_hasSCNP_of_contains_4231 h4231
  exact ⟨u, hle, not_hasSupportSCNP_of_not_hasSCNP hnot⟩

/-- Direct corollary under the monomial-support equality definition `HasSupportSCNP`
(An–Tung–Zhang Def. 3.1; Shah Def. 1.3) for `1324`. -/
theorem exists_not_hasSupportSCNP_of_contains_1324 {n : ℕ} {u : Equiv.Perm (Fin n)}
    (h1324 : ContainsPattern u pattern1324) :
    ∃ w : Equiv.Perm (Fin n), BruhatLe u w ∧ ¬ HasSupportSCNP u w := by
  obtain ⟨w, hle, hnot⟩ := exists_not_hasSCNP_of_contains_1324 h1324
  exact ⟨w, hle, not_hasSupportSCNP_of_not_hasSCNP hnot⟩

end MainTheorems

end PostnikovStanley

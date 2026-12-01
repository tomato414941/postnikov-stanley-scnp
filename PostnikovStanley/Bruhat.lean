module

public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic

/-!
# Strong Bruhat Order on Finite Symmetric Groups

Reusable formalization of the cover-generated strong Bruhat order on `Equiv.Perm (Fin n)`,
including:
- inversion count `invCount`,
- Bruhat cover steps `BruhatCoverStep` and uniqueness of the covering transposition,
- exact length increment `invCount_of_bruhatCoverStep`,
- saturated chains `SaturatedChain u w` with canonical `Fintype` instance,
- Ehresmann's tableau/rank-matrix criterion `bruhatLe_iff_rankLe`,
- left-reversal (`w₀ * ·`) and reverse-complement conjugation (`w₀ * · * w₀`) symmetries.
-/

set_option autoImplicit false

@[expose] public section

namespace PostnikovStanley

open scoped BigOperators

section Definitions

/-- Number of inversions of `w : Equiv.Perm (Fin n)`: pairs `(i, j)` with `i < j` and `w j < w i`. -/
def invCount {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1).card

/-- `BruhatCoverStep u v a b` means `v = u * swap a b` is a Bruhat cover of `u` swapping positions
`a < b` with `u a < u b` and no intermediate position `c ∈ (a, b)` having `u a < u c < u b`. -/
def BruhatCoverStep {n : ℕ} (u v : Equiv.Perm (Fin n)) (a b : Fin n) : Prop :=
  a < b ∧ u a < u b ∧
    (∀ c : Fin n, a < c → c < b → ¬ (u a < u c ∧ u c < u b)) ∧
    v = u * Equiv.swap a b

/-- Strong Bruhat covering relation `u ⋖ v`. -/
def BruhatCover {n : ℕ} (u v : Equiv.Perm (Fin n)) : Prop :=
  ∃ a b : Fin n, BruhatCoverStep u v a b

/-- A saturated chain `u = u₀ ⋖ u₁ ⋖ ⋯ ⋖ u_k = w` in strong Bruhat order on `Equiv.Perm (Fin n)`. -/
inductive SaturatedChain {n : ℕ} : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Type where
  | nil (w : Equiv.Perm (Fin n)) : SaturatedChain w w
  | cons {u v w : Equiv.Perm (Fin n)} (a b : Fin n)
      (h : BruhatCoverStep u v a b) (rest : SaturatedChain v w) : SaturatedChain u w

/-- Cover-generated strong Bruhat order: `u ≤ w` iff there is a saturated chain from `u` to `w`. -/
def BruhatLe {n : ℕ} (u w : Equiv.Perm (Fin n)) : Prop :=
  Nonempty (SaturatedChain u w)

/-- Rank-matrix entry `R_u(r, c) = #{i ≤ r | c ≤ u i}`. -/
def rankCount {n : ℕ} (u : Equiv.Perm (Fin n)) (r c : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => i ≤ r ∧ c ≤ u i).card

/-- Ehresmann's rank-matrix partial order: `∀ r c, R_u(r, c) ≤ R_w(r, c)`. -/
def RankLe {n : ℕ} (u w : Equiv.Perm (Fin n)) : Prop :=
  ∀ r c : Fin n, rankCount u r c ≤ rankCount w r c

end Definitions

section CoverBasics

lemma bruhatCoverStep_unique {n : ℕ} {u v : Equiv.Perm (Fin n)} {a₁ b₁ a₂ b₂ : Fin n}
    (h₁ : BruhatCoverStep u v a₁ b₁) (h₂ : BruhatCoverStep u v a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hswap : Equiv.swap a₁ b₁ = Equiv.swap a₂ b₂ := mul_left_cancel (h₁.2.2.2.symm.trans h₂.2.2.2)
  have ha₁ : Equiv.swap a₂ b₂ a₁ = b₁ := by
    rw [← hswap, Equiv.swap_apply_left]
  have hb₁ : Equiv.swap a₂ b₂ b₁ = a₁ := by
    rw [← hswap, Equiv.swap_apply_right]
  have hne₁ : a₁ ≠ b₁ := ne_of_lt h₁.1
  have ha₁_mem : a₁ = a₂ ∨ a₁ = b₂ := by
    by_contra h
    push Not at h
    rw [Equiv.swap_apply_of_ne_of_ne h.1 h.2] at ha₁
    exact hne₁ ha₁
  have hb₁_mem : b₁ = a₂ ∨ b₁ = b₂ := by
    by_contra h
    push Not at h
    rw [Equiv.swap_apply_of_ne_of_ne h.1 h.2] at hb₁
    exact hne₁ hb₁.symm
  rcases ha₁_mem with rfl | rfl <;> rcases hb₁_mem with rfl | rfl
  · exact absurd rfl hne₁
  · exact ⟨rfl, rfl⟩
  · exact absurd (lt_trans h₁.1 h₂.1) (lt_irrefl _)
  · exact absurd rfl hne₁

/-- Applying a Bruhat cover step increases `invCount` by exactly `1`. -/
lemma invCount_of_bruhatCoverStep {n : ℕ} {u v : Equiv.Perm (Fin n)} {a b : Fin n}
    (h : BruhatCoverStep u v a b) : invCount v = invCount u + 1 := by
  rcases h with ⟨hab, huv, hmid, rfl⟩
  let S_u := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ u p.2 < u p.1
  let S_v := Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ (u * Equiv.swap a b) p.2 < (u * Equiv.swap a b) p.1
  have hab_mem_v : (a, b) ∈ S_v := by
    simp only [S_v, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [Equiv.Perm.mul_apply] using And.intro hab huv
  have hab_not_u : (a, b) ∉ S_u := by
    simp [S_u, not_lt.mpr (le_of_lt huv)]
  -- Involution on Fin n × Fin n swapping (c, a) ↔ (c, b) for c < a, and (a, c) ↔ (b, c) for b < c.
  let φ : Fin n × Fin n → Fin n × Fin n := fun p =>
    if p.1 < a ∧ p.2 = a then (p.1, b)
    else if p.1 < a ∧ p.2 = b then (p.1, a)
    else if p.1 = a ∧ b < p.2 then (b, p.2)
    else if p.1 = b ∧ b < p.2 then (a, p.2)
    else p
  have hφ_invol : ∀ p, φ (φ p) = p := by
    intro ⟨i, j⟩
    have hne : a ≠ b := ne_of_lt hab
    by_cases h1 : i < a ∧ j = a
    · rcases h1 with ⟨hia, rfl⟩
      simp [φ, hia, hne.symm]
    · by_cases h2 : i < a ∧ j = b
      · rcases h2 with ⟨hia, rfl⟩
        simp [φ, hia, hne.symm]
      · by_cases h3 : i = a ∧ b < j
        · rcases h3 with ⟨rfl, hbj⟩
          simp [φ, hbj, hne.symm, not_lt.mpr (le_of_lt hab)]
        · by_cases h4 : i = b ∧ b < j
          · rcases h4 with ⟨rfl, hbj⟩
            simp [φ, hbj, hne.symm, not_lt.mpr (le_of_lt hab)]
          · simp [φ, h1, h2, h3, h4]
  have hφ_maps : ∀ p ∈ S_u, φ p ∈ S_v.erase (a, b) := by
    intro ⟨i, j⟩ hp
    simp only [S_u, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hij, hval⟩
    have hne : a ≠ b := ne_of_lt hab
    simp only [Finset.mem_erase, S_v, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [Equiv.Perm.mul_apply]
    by_cases h1 : i < a ∧ j = a
    · rcases h1 with ⟨hia, hja⟩
      rw [hja] at hij hval ⊢
      have hφ_eq : φ (i, a) = (i, b) := by simp [φ, hia]
      rw [hφ_eq]
      refine ⟨by intro heq; exact absurd (Prod.mk.inj heq).1 (ne_of_lt hia),
        lt_trans hia hab, ?_⟩
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (ne_of_lt hia)
        (ne_of_lt (lt_trans hia hab))]
      exact hval
    · by_cases h2 : i < a ∧ j = b
      · rcases h2 with ⟨hia, hjb⟩
        rw [hjb] at hij hval ⊢
        have hφ_eq : φ (i, b) = (i, a) := by simp [φ, hia, hne.symm]
        rw [hφ_eq]
        refine ⟨by intro heq; exact absurd (Prod.mk.inj heq).1 (ne_of_lt hia), hia, ?_⟩
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_lt hia)
          (ne_of_lt (lt_trans hia hab))]
        exact hval
      · by_cases h3 : i = a ∧ b < j
        · rcases h3 with ⟨hia, hbj⟩
          rw [hia] at hij hval ⊢
          have hφ_eq : φ (a, j) = (b, j) := by simp [φ, hbj]
          rw [hφ_eq]
          refine ⟨by intro heq; exact absurd (Prod.mk.inj heq).1 hne.symm, hbj, ?_⟩
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hab hbj))
            (ne_of_gt hbj)]
          exact hval
        · by_cases h4 : i = b ∧ b < j
          · rcases h4 with ⟨hib, hbj⟩
            rw [hib] at hij hval ⊢
            have hφ_eq : φ (b, j) = (a, j) := by simp [φ, hbj, hne.symm, not_lt.mpr (le_of_lt hab)]
            rw [hφ_eq]
            refine ⟨by intro heq; exact absurd (Prod.mk.inj heq).2 (ne_of_gt hbj),
              lt_trans hab hbj, ?_⟩
            rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hab hbj))
              (ne_of_gt hbj)]
            exact hval
          · have hφ_eq : φ (i, j) = (i, j) := by simp [φ, h1, h2, h3, h4]
            rw [hφ_eq]
            have hne_ab : (i, j) ≠ (a, b) := by
              intro heq
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              exact not_lt.mpr (le_of_lt huv) hval
            refine ⟨hne_ab, hij, ?_⟩
            by_cases hia : i = a
            · rw [hia] at hij hval hne_ab h3 ⊢
              have hjb : j < b := by
                rcases lt_trichotomy j b with hlt | rfl | hgt
                · exact hlt
                · exact absurd rfl hne_ab
                · exact absurd ⟨rfl, hgt⟩ h3
              rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hij) (ne_of_lt hjb)]
              exact lt_trans hval huv
            · by_cases hib : i = b
              · rw [hib] at hij h4
                exact absurd ⟨rfl, hij⟩ h4
              · by_cases hja : j = a
                · rw [hja] at hij h1
                  exact absurd ⟨hij, rfl⟩ h1
                · by_cases hjb : j = b
                  · rw [hjb] at hij hval h2 ⊢
                    have hai : a < i := by
                      rcases lt_trichotomy i a with hlt | heq | hgt
                      · exact absurd ⟨hlt, rfl⟩ h2
                      · exact absurd heq hia
                      · exact hgt
                    rw [Equiv.swap_apply_right,
                      Equiv.swap_apply_of_ne_of_ne (ne_of_gt hai) (ne_of_lt hij)]
                    exact lt_trans huv hval
                  · rw [Equiv.swap_apply_of_ne_of_ne hja hjb,
                      Equiv.swap_apply_of_ne_of_ne hia hib]
                    exact hval
  have hφ_maps_back : ∀ p ∈ S_v.erase (a, b), φ p ∈ S_u := by
    intro ⟨i, j⟩ hp
    simp only [Finset.mem_erase, S_v, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Equiv.Perm.mul_apply] at hp
    rcases hp with ⟨hne_ab, hij, hval⟩
    have hne : a ≠ b := ne_of_lt hab
    simp only [S_u, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : i < a ∧ j = a
    · rcases h1 with ⟨hia, hja⟩
      rw [hja] at hij hval ⊢
      have hφ_eq : φ (i, a) = (i, b) := by simp [φ, hia]
      rw [hφ_eq]
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_lt hia)
        (ne_of_lt (lt_trans hia hab))] at hval
      exact ⟨lt_trans hia hab, hval⟩
    · by_cases h2 : i < a ∧ j = b
      · rcases h2 with ⟨hia, hjb⟩
        rw [hjb] at hij hval ⊢
        have hφ_eq : φ (i, b) = (i, a) := by simp [φ, hia, hne.symm]
        rw [hφ_eq]
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (ne_of_lt hia)
          (ne_of_lt (lt_trans hia hab))] at hval
        exact ⟨hia, hval⟩
      · by_cases h3 : i = a ∧ b < j
        · rcases h3 with ⟨hia, hbj⟩
          rw [hia] at hij hval ⊢
          have hφ_eq : φ (a, j) = (b, j) := by simp [φ, hbj]
          rw [hφ_eq]
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hab hbj))
            (ne_of_gt hbj)] at hval
          exact ⟨hbj, hval⟩
        · by_cases h4 : i = b ∧ b < j
          · rcases h4 with ⟨hib, hbj⟩
            rw [hib] at hij hval ⊢
            have hφ_eq : φ (b, j) = (a, j) := by simp [φ, hbj, hne.symm, not_lt.mpr (le_of_lt hab)]
            rw [hφ_eq]
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hab hbj))
              (ne_of_gt hbj)] at hval
            exact ⟨lt_trans hab hbj, hval⟩
          · have hφ_eq : φ (i, j) = (i, j) := by simp [φ, h1, h2, h3, h4]
            rw [hφ_eq]
            refine ⟨hij, ?_⟩
            by_cases hia : i = a
            · rw [hia] at hij hval hne_ab h3 ⊢
              have hjb : j < b := by
                rcases lt_trichotomy j b with hlt | rfl | hgt
                · exact hlt
                · exact absurd rfl hne_ab
                · exact absurd ⟨rfl, hgt⟩ h3
              rw [Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne (ne_of_gt hij) (ne_of_lt hjb)] at hval
              have hnot := hmid j hij hjb
              by_contra hle
              push Not at hle
              exact hnot ⟨lt_of_le_of_ne hle (fun heq => (ne_of_lt hij) (u.injective heq)), hval⟩
            · by_cases hib : i = b
              · rw [hib] at hij h4
                exact absurd ⟨rfl, hij⟩ h4
              · by_cases hja : j = a
                · rw [hja] at hij h1
                  exact absurd ⟨hij, rfl⟩ h1
                · by_cases hjb : j = b
                  · rw [hjb] at hij hval h2 ⊢
                    have hai : a < i := by
                      rcases lt_trichotomy i a with hlt | heq | hgt
                      · exact absurd ⟨hlt, rfl⟩ h2
                      · exact absurd heq hia
                      · exact hgt
                    rw [Equiv.swap_apply_right,
                      Equiv.swap_apply_of_ne_of_ne (ne_of_gt hai) (ne_of_lt hij)] at hval
                    have hnot := hmid i hai hij
                    by_contra hle
                    push Not at hle
                    exact hnot ⟨hval, lt_of_le_of_ne hle (fun heq => (ne_of_lt hij) (u.injective heq))⟩
                  · rw [Equiv.swap_apply_of_ne_of_ne hja hjb,
                      Equiv.swap_apply_of_ne_of_ne hia hib] at hval
                    exact hval
  have hcard : S_u.card = (S_v.erase (a, b)).card := by
    refine Finset.card_bij (fun p _ => φ p) hφ_maps ?_ ?_
    · intro p₁ _ p₂ _ heq
      have := congrArg φ heq
      simpa [hφ_invol] using this
    · intro q hq
      exact ⟨φ q, hφ_maps_back q hq, hφ_invol q⟩
  change S_v.card = S_u.card + 1
  rw [hcard, Finset.card_erase_add_one hab_mem_v]

end CoverBasics

section ChainBasics

namespace SaturatedChain

/-- Number of cover steps in a saturated chain. -/
def length {n : ℕ} : ∀ {u w : Equiv.Perm (Fin n)}, SaturatedChain u w → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ _ rest => rest.length + 1

/-- Ordered list of covering swap pairs `(a, b)` along a saturated chain. -/
def steps {n : ℕ} : ∀ {u w : Equiv.Perm (Fin n)}, SaturatedChain u w → List (Fin n × Fin n)
  | _, _, .nil _ => []
  | _, _, .cons a b _ rest => (a, b) :: rest.steps

lemma length_steps {n : ℕ} {u w : Equiv.Perm (Fin n)} (C : SaturatedChain u w) :
    C.steps.length = C.length := by
  induction C with
  | nil _ => rfl
  | cons _ _ _ _ ih => simp [steps, length, ih]

lemma invCount_add_length {n : ℕ} {u w : Equiv.Perm (Fin n)} (C : SaturatedChain u w) :
    invCount u + C.length = invCount w := by
  induction C with
  | nil _ => simp [length]
  | cons _ _ h rest ih =>
    have hstep := invCount_of_bruhatCoverStep h
    simp only [length]
    omega

lemma invCount_le_of_chain {n : ℕ} {u w : Equiv.Perm (Fin n)} (C : SaturatedChain u w) :
    invCount u ≤ invCount w := by
  have := invCount_add_length C
  omega

lemma length_eq_invCount_sub {n : ℕ} {u w : Equiv.Perm (Fin n)} (C : SaturatedChain u w) :
    C.length = invCount w - invCount u := by
  have := invCount_add_length C
  omega

/-- Concatenate two saturated chains. -/
def append {n : ℕ} : ∀ {u v w : Equiv.Perm (Fin n)},
    SaturatedChain u v → SaturatedChain v w → SaturatedChain u w
  | _, _, _, .nil _, C₂ => C₂
  | _, _, _, .cons a b h rest, C₂ => .cons a b h (rest.append C₂)

lemma steps_append {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (C₁ : SaturatedChain u v) (C₂ : SaturatedChain v w) :
    (C₁.append C₂).steps = C₁.steps ++ C₂.steps := by
  induction C₁ with
  | nil _ => rfl
  | cons _ _ _ _ ih => simp [append, steps, ih]

lemma steps_injective {n : ℕ} {u w : Equiv.Perm (Fin n)} :
    Function.Injective (steps (n := n) (u := u) (w := w)) := by
  intro C₁ C₂ h
  induction C₁ with
  | nil _ =>
    cases C₂ with
    | nil _ => rfl
    | cons _ _ _ _ => simp [steps] at h
  | cons a₁ b₁ h₁ rest₁ ih =>
    cases C₂ with
    | nil _ => simp [steps] at h
    | cons a₂ b₂ h₂ rest₂ =>
      simp only [steps, List.cons.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, hrest⟩
      have hv : _ = _ := h₁.2.2.2.trans h₂.2.2.2.symm
      subst hv
      have := ih hrest
      subst this
      rfl

instance instDecidableEq {n : ℕ} {u w : Equiv.Perm (Fin n)} :
    DecidableEq (SaturatedChain u w) :=
  fun C₁ C₂ => decidable_of_iff (C₁.steps = C₂.steps) steps_injective.eq_iff

instance instFinite {n : ℕ} {u w : Equiv.Perm (Fin n)} :
    Finite (SaturatedChain u w) := by
  let Φ : Equiv.Perm (Fin n) → ℕ := fun z => ∑ i : Fin n, i.1 * (z i).1
  have hΦ : ∀ {x y : Equiv.Perm (Fin n)} {a b : Fin n},
      BruhatCoverStep x y a b → Φ y < Φ x := by
    intro x y a b hcov
    rcases hcov with ⟨hab, hxy, _, rfl⟩
    have hne : a ≠ b := ne_of_lt hab
    have hba : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    have hsplit : ∀ f : Fin n → ℕ,
        (∑ i : Fin n, f i) =
          f a + f b + ∑ i ∈ (Finset.univ.erase a).erase b, f i := fun f => by
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
        ← Finset.add_sum_erase (Finset.univ.erase a) f hba, Nat.add_assoc]
    have hrest :
        ∑ i ∈ (Finset.univ.erase a).erase b, i.1 * ((x * Equiv.swap a b) i).1 =
        ∑ i ∈ (Finset.univ.erase a).erase b, i.1 * (x i).1 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hib : i ≠ b := (Finset.mem_erase.mp hi).1
      have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia hib]
    have hva : (x * Equiv.swap a b) a = x b := by simp [Equiv.Perm.mul_apply]
    have hvb : (x * Equiv.swap a b) b = x a := by simp [Equiv.Perm.mul_apply]
    show (∑ i : Fin n, i.1 * ((x * Equiv.swap a b) i).1) < ∑ i : Fin n, i.1 * (x i).1
    rw [hsplit (fun i => i.1 * ((x * Equiv.swap a b) i).1),
      hsplit (fun i => i.1 * (x i).1), hrest, hva, hvb]
    have hd1 : b.1 = a.1 + (b.1 - a.1) := by have : a.1 < b.1 := hab; omega
    have hd2 : (x b).1 = (x a).1 + ((x b).1 - (x a).1) := by have : (x a).1 < (x b).1 := hxy; omega
    have hpos : 0 < (b.1 - a.1) * ((x b).1 - (x a).1) :=
      Nat.mul_pos (by have : a.1 < b.1 := hab; omega) (by have : (x a).1 < (x b).1 := hxy; omega)
    have hlt : a.1 * (x b).1 + b.1 * (x a).1 < a.1 * (x a).1 + b.1 * (x b).1 := by
      rw [hd1, hd2, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega
  let toSteps : ∀ {x y : Equiv.Perm (Fin n)}, SaturatedChain x y → List (Fin n × Fin n) :=
    fun C => SaturatedChain.rec (motive := fun _ _ _ => List (Fin n × Fin n))
      (fun _ => []) (fun a b _ _ ih => (a, b) :: ih) C
  have hlen : ∀ {x y : Equiv.Perm (Fin n)} (C : SaturatedChain x y),
      (toSteps C).length + Φ y ≤ Φ x := by
    intro x y C
    induction C with
    | nil _ => simp [toSteps]
    | cons a b h rest ih =>
      have hstep := hΦ h
      change (toSteps rest).length + 1 + Φ _ ≤ Φ _
      omega
  have hinj : ∀ {x y : Equiv.Perm (Fin n)} (C₁ C₂ : SaturatedChain x y),
      toSteps C₁ = toSteps C₂ → C₁ = C₂ := by
    intro x y C₁ C₂ h
    induction C₁ with
    | nil _ =>
      cases C₂ with
      | nil _ => rfl
      | cons _ _ _ _ => simp [toSteps] at h
    | cons a₁ b₁ h₁ rest₁ ih =>
      cases C₂ with
      | nil _ => simp [toSteps] at h
      | cons a₂ b₂ h₂ rest₂ =>
        change (a₁, b₁) :: toSteps rest₁ = (a₂, b₂) :: toSteps rest₂ at h
        simp only [List.cons.injEq, Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl, rfl⟩, hrest⟩
        have hv : _ = _ := h₁.2.2.2.trans h₂.2.2.2.symm
        subst hv
        have := ih rest₂ hrest
        subst this
        rfl
  let f : SaturatedChain u w → Σ k : Fin (Φ u + 1), Fin k.1 → Fin n × Fin n :=
    fun C => ⟨⟨(toSteps C).length, Nat.lt_succ_of_le (by have := hlen C; omega)⟩,
      fun i => (toSteps C).get i⟩
  refine Finite.of_injective f ?_
  intro C₁ C₂ heq
  apply hinj
  have hlen_eq : (toSteps C₁).length = (toSteps C₂).length :=
    congrArg (fun x => x.1.1) heq
  refine List.ext_get hlen_eq fun i hi₁ hi₂ => ?_
  have hf : ∀ (a b : Σ k : Fin (Φ u + 1), Fin k.1 → Fin n × Fin n),
      a = b → ∀ (j : ℕ) (hj₁ : j < a.1.1) (hj₂ : j < b.1.1), a.2 ⟨j, hj₁⟩ = b.2 ⟨j, hj₂⟩ := by
    rintro a _ rfl j hj₁ hj₂; rfl
  exact hf (f C₁) (f C₂) heq i hi₁ hi₂

noncomputable instance instFintype {n : ℕ} {u w : Equiv.Perm (Fin n)} :
    Fintype (SaturatedChain u w) :=
  Fintype.ofFinite _

end SaturatedChain

lemma bruhatLe_refl {n : ℕ} (w : Equiv.Perm (Fin n)) : BruhatLe w w :=
  ⟨.nil w⟩

lemma bruhatLe_trans {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (h₁ : BruhatLe u v) (h₂ : BruhatLe v w) : BruhatLe u w :=
  ⟨h₁.some.append h₂.some⟩

lemma bruhatLe_antisymm {n : ℕ} {u w : Equiv.Perm (Fin n)}
    (h₁ : BruhatLe u w) (h₂ : BruhatLe w u) : u = w := by
  obtain ⟨C₁⟩ := h₁
  obtain ⟨C₂⟩ := h₂
  have hlen : C₁.length = 0 := by
    have h1 := C₁.invCount_add_length
    have h2 := C₂.invCount_add_length
    omega
  cases C₁ with
  | nil _ => rfl
  | cons _ _ _ _ => simp [SaturatedChain.length] at hlen

end ChainBasics

section EhresmannCriterion

lemma rankCount_swap_of_lt {n : ℕ} (u : Equiv.Perm (Fin n)) {a b : Fin n}
    (hab : a < b) (huv : u a < u b) (r c : Fin n) :
    rankCount (u * Equiv.swap a b) r c =
      rankCount u r c + if a ≤ r ∧ r < b ∧ u a < c ∧ c ≤ u b then 1 else 0 := by
  let S_u := Finset.univ.filter fun i : Fin n => i ≤ r ∧ c ≤ u i
  let S_v := Finset.univ.filter fun i : Fin n => i ≤ r ∧ c ≤ (u * Equiv.swap a b) i
  change S_v.card = S_u.card + _
  have hne : a ≠ b := ne_of_lt hab
  by_cases hbox : a ≤ r ∧ r < b ∧ u a < c ∧ c ≤ u b
  · rcases hbox with ⟨har, hrb, huac, hcub⟩
    rw [ite_eq_left ⟨har, hrb, huac, hcub⟩]
    have ha_not : a ∉ S_u := by simp [S_u, not_le.mpr huac]
    have hS : S_v = insert a S_u := by
      ext i
      simp only [S_v, S_u, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [Equiv.Perm.mul_apply]
      by_cases hia : i = a
      · subst hia
        simp [har, hcub]
      · by_cases hib : i = b
        · subst hib
          simp [not_le.mpr hrb, hne.symm]
        · simp [hia, Equiv.swap_apply_of_ne_of_ne hia hib]
    rw [hS, Finset.card_insert_of_notMem ha_not]
  · rw [ite_eq_right hbox]
    simp only [add_zero]
    -- Show S_v and S_u have the same cardinality via swap a b when both a, b ≤ r, else equality.
    by_cases hbr : b ≤ r
    · refine Finset.card_bij (fun i _ => Equiv.swap a b i) ?_ ?_ ?_
      · intro i hi
        simp only [S_v, S_u, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simp only [Equiv.Perm.mul_apply] at hi
        refine ⟨?_, hi.2⟩
        by_cases hia : i = a
        · subst hia; simpa using hbr
        · by_cases hib : i = b
          · subst hib; simpa using le_trans (le_of_lt hab) hbr
          · rw [Equiv.swap_apply_of_ne_of_ne hia hib]; exact hi.1
      · intro i₁ _ i₂ _ h
        exact (Equiv.swap a b).injective h
      · intro j hj
        refine ⟨Equiv.swap a b j, ?_, by simp⟩
        simp only [S_v, S_u, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        simp only [Equiv.Perm.mul_apply]
        refine ⟨?_, by simpa using hj.2⟩
        by_cases hja : j = a
        · subst hja; simpa using hbr
        · by_cases hjb : j = b
          · subst hjb; simpa using le_trans (le_of_lt hab) hbr
          · rw [Equiv.swap_apply_of_ne_of_ne hja hjb]; exact hj.1
    · push Not at hbr
      have hS : S_v = S_u := by
        ext i
        simp only [S_v, S_u, Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [Equiv.Perm.mul_apply]
        by_cases hia : i = a
        · rw [hia]
          by_cases har : a ≤ r
          · have hnot : ¬ (u a < c ∧ c ≤ u b) := fun hc => hbox ⟨har, hbr, hc.1, hc.2⟩
            simp only [har, true_and, Equiv.swap_apply_left]
            constructor <;> intro h
            · by_contra hlt; push Not at hlt; exact hnot ⟨hlt, h⟩
            · exact le_trans h (le_of_lt huv)
          · simp [har]
        · by_cases hib : i = b
          · rw [hib]; simp [not_le.mpr hbr]
          · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
      rw [hS]

lemma rankLe_of_bruhatCoverStep {n : ℕ} {u v : Equiv.Perm (Fin n)} {a b : Fin n}
    (h : BruhatCoverStep u v a b) : RankLe u v := by
  intro r c
  rw [h.2.2.2, rankCount_swap_of_lt u h.1 h.2.1 r c]
  omega

lemma rankLe_of_bruhatLe {n : ℕ} {u w : Equiv.Perm (Fin n)} (h : BruhatLe u w) : RankLe u w := by
  obtain ⟨C⟩ := h
  induction C with
  | nil _ => intro r c; exact le_rfl
  | cons _ _ hstep _ ih =>
    intro r c
    exact le_trans (rankLe_of_bruhatCoverStep hstep r c) (ih r c)

lemma rankLe_refl {n : ℕ} (w : Equiv.Perm (Fin n)) : RankLe w w :=
  fun _ _ => le_rfl

lemma rankLe_trans {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (h₁ : RankLe u v) (h₂ : RankLe v w) : RankLe u w :=
  fun r c => le_trans (h₁ r c) (h₂ r c)

/-- Constructive Ehresmann cover step: if `RankLe u w` and `u ≠ w`, picking the largest value `v`
with `u⁻¹ v ≠ w⁻¹ v` and `a ∈ [w⁻¹ v, u⁻¹ v)` maximizing `u a < v` produces a Bruhat cover
`u ⋖ u * swap a (u⁻¹ v)` staying below `w` in `RankLe`. -/
lemma exists_cover_of_rankLe_ne {n : ℕ} {u w : Equiv.Perm (Fin n)}
    (hle : RankLe u w) (hne : u ≠ w) :
    ∃ (a b : Fin n), BruhatCoverStep u (u * Equiv.swap a b) a b ∧ RankLe (u * Equiv.swap a b) w := by
  -- Set of values where u⁻¹ and w⁻¹ disagree.
  let D : Finset (Fin n) := Finset.univ.filter fun val => u.symm val ≠ w.symm val
  have hDne : D.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hne
    have hsymm : u.symm = w.symm := Equiv.ext fun val => by
      by_contra hneq
      have : val ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩
      rw [h] at this
      exact Finset.notMem_empty _ this
    exact Equiv.ext fun i => by
      simpa using congrArg (fun e : Equiv.Perm (Fin n) => e.symm i) hsymm
  let val := D.max' hDne
  have hval_mem : val ∈ D := Finset.max'_mem D hDne
  have hval_ne : u.symm val ≠ w.symm val := (Finset.mem_filter.mp hval_mem).2
  have hgt_eq : ∀ val' : Fin n, val < val' → u.symm val' = w.symm val' := by
    intro val' hlt
    by_contra hneq
    have hmem : val' ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩
    exact absurd (Finset.le_max' D val' hmem) (not_le.mpr hlt)
  -- Above `val`, `u` and `w` occupy the exact same positions.
  have hgt_iff : ∀ (i : Fin n) (val' : Fin n), val < val' → (u i = val' ↔ w i = val') := by
    intro i val' hlt
    have heq := hgt_eq val' hlt
    constructor <;> intro h
    · have : i = u.symm val' := by rw [← h, Equiv.symm_apply_apply]
      rw [this, heq, Equiv.apply_symm_apply]
    · have : i = w.symm val' := by rw [← h, Equiv.symm_apply_apply]
      rw [this, ← heq, Equiv.apply_symm_apply]
  have hgt_set_eq : ∀ r : Fin n,
      (Finset.univ.filter fun i : Fin n => i ≤ r ∧ val < u i) =
      (Finset.univ.filter fun i : Fin n => i ≤ r ∧ val < w i) := by
    intro r
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨hir, hlt⟩
    · exact ⟨hir, by rw [(hgt_iff i (u i) hlt).mp rfl]; exact hlt⟩
    · exact ⟨hir, by rw [(hgt_iff i (w i) hlt).mpr rfl]; exact hlt⟩
  let x := u.symm val
  let y := w.symm val
  have hxy_ne : x ≠ y := hval_ne
  -- Show y < x by evaluating rankCount at (x, val).
  have hyx : y < x := by
    by_contra hle_xy
    push Not at hle_xy
    have hxy : x < y := lt_of_le_of_ne hle_xy hxy_ne
    have hru : rankCount u x val =
        (Finset.univ.filter fun i : Fin n => i ≤ x ∧ val < u i).card + 1 := by
      have hdisj : (Finset.univ.filter fun i : Fin n => i ≤ x ∧ val ≤ u i) =
          insert x (Finset.univ.filter fun i : Fin n => i ≤ x ∧ val < u i) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hix, hvu⟩
          rcases eq_or_lt_of_le hvu with heq | hlt
          · left; exact u.injective (by simp [x, heq])
          · right; exact ⟨hix, hlt⟩
        · rintro (rfl | ⟨hix, hlt⟩)
          · exact ⟨le_rfl, by simp [x]⟩
          · exact ⟨hix, le_of_lt hlt⟩
      have hx_not : x ∉ Finset.univ.filter fun i : Fin n => i ≤ x ∧ val < u i := by
        simp [x]
      rw [rankCount, hdisj, Finset.card_insert_of_notMem hx_not]
    have hrw : rankCount w x val =
        (Finset.univ.filter fun i : Fin n => i ≤ x ∧ val < w i).card := by
      rw [rankCount]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨hix, hvw⟩
      · refine ⟨hix, lt_of_le_of_ne hvw ?_⟩
        intro heq
        have : i = y := w.injective (by simp [y, heq])
        subst this
        exact absurd (lt_of_le_of_lt hix hxy) (lt_irrefl _)
      · exact ⟨hix, le_of_lt hvw⟩
    have hstep := hle x val
    rw [hru, hrw, hgt_set_eq x] at hstep
    omega
  -- Show u y < val.
  have huy_lt : u y < val := by
    rcases lt_trichotomy (u y) val with hlt | heq | hgt
    · exact hlt
    · exact absurd (u.injective (by simp [x, heq])) hxy_ne.symm
    · have : w y = u y := (hgt_iff y (u y) hgt).mp rfl
      rw [Equiv.apply_symm_apply] at this
      exact absurd this.symm (ne_of_gt hgt)
  -- Choose a ∈ [y, x) with u a < val maximizing u a.
  let Cands : Finset (Fin n) := Finset.univ.filter fun i : Fin n => y ≤ i ∧ i < x ∧ u i < val
  have hCne : Cands.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hyx, huy_lt⟩⟩
  obtain ⟨a, ha_mem, ha_max⟩ := Finset.exists_max_image Cands u hCne
  have ha_prop := (Finset.mem_filter.mp ha_mem).2
  rcases ha_prop with ⟨hya, hax, hua_lt⟩
  refine ⟨a, x, ?_, ?_⟩
  · -- Prove BruhatCoverStep u (u * swap a x) a x.
    refine ⟨hax, by simpa [x] using hua_lt, ?_, rfl⟩
    intro c hac hcx ⟨huac, hucv⟩
    have hc_mem : c ∈ Cands :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hya (le_of_lt hac), hcx,
        by simpa [x] using hucv⟩
    exact absurd (ha_max c hc_mem) (not_le.mpr huac)
  · -- Prove RankLe (u * swap a x) w.
    intro r c
    rw [rankCount_swap_of_lt u hax (by simpa [x] using hua_lt) r c]
    by_cases hbox : a ≤ r ∧ r < x ∧ u a < c ∧ c ≤ u x
    · rw [ite_eq_left hbox]
      rcases hbox with ⟨har, hrx, huac, hcux⟩
      have hcv : c ≤ val := by simpa [x] using hcux
      -- Split rankCount u r c at y: for i ∈ [y, r], c ≤ u i forces val < u i!
      have hsub_u : (Finset.univ.filter fun i : Fin n => i ≤ r ∧ c ≤ u i) ⊆
          (Finset.univ.filter fun i : Fin n => i < y ∧ c ≤ u i) ∪
          (Finset.univ.filter fun i : Fin n => y ≤ i ∧ i ≤ r ∧ val < u i) := by
        intro i hi
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_cases hiy : i < y
        · left; exact ⟨hiy, hi.2⟩
        · right
          push Not at hiy
          refine ⟨hiy, hi.1, ?_⟩
          have hix : i < x := lt_of_le_of_lt hi.1 hrx
          rcases lt_trichotomy (u i) val with hlt | heq | hgt
          · have hi_mem : i ∈ Cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiy, hix, hlt⟩
            have := ha_max i hi_mem
            exact absurd (lt_of_lt_of_le huac hi.2) (not_lt.mpr this)
          · have : i = x := u.injective (by simp [x, heq])
            exact absurd this (ne_of_lt hix)
          · exact hgt
      have hdisj_u : Disjoint
          (Finset.univ.filter fun i : Fin n => i < y ∧ c ≤ u i)
          (Finset.univ.filter fun i : Fin n => y ≤ i ∧ i ≤ r ∧ val < u i) := by
        rw [Finset.disjoint_left]
        intro i hi₁ hi₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        exact absurd (lt_of_lt_of_le hi₁.1 hi₂.1) (lt_irrefl _)
      have hcard_u : rankCount u r c ≤
          (Finset.univ.filter fun i : Fin n => i < y ∧ c ≤ u i).card +
          (Finset.univ.filter fun i : Fin n => y ≤ i ∧ i ≤ r ∧ val < u i).card := by
        rw [rankCount, ← Finset.card_union_of_disjoint hdisj_u]
        exact Finset.card_le_card hsub_u
      -- Similarly for w: union of {i < y, c ≤ w i}, {y ≤ i ≤ r, val < w i}, and {y}.
      have hmid_eq : (Finset.univ.filter fun i : Fin n => y ≤ i ∧ i ≤ r ∧ val < u i) =
          (Finset.univ.filter fun i : Fin n => y ≤ i ∧ i ≤ r ∧ val < w i) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> rintro ⟨hiy, hir, hlt⟩
        · exact ⟨hiy, hir, by rw [(hgt_iff i (u i) hlt).mp rfl]; exact hlt⟩
        · exact ⟨hiy, hir, by rw [(hgt_iff i (w i) hlt).mpr rfl]; exact hlt⟩
      have hsub_w : insert y
          ((Finset.univ.filter fun i : Fin n => i < y ∧ c ≤ w i) ∪
           (Finset.univ.filter fun i : Fin n => y ≤ i ∧ i ≤ r ∧ val < w i)) ⊆
          (Finset.univ.filter fun i : Fin n => i ≤ r ∧ c ≤ w i) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and] at hi ⊢
        rcases hi with rfl | ⟨hiy, hcw⟩ | ⟨_, hir, hvw⟩
        · exact ⟨le_trans hya har, by simpa [y] using hcv⟩
        · exact ⟨le_trans (le_of_lt hiy) (le_trans hya har), hcw⟩
        · exact ⟨hir, le_trans hcv (le_of_lt hvw)⟩
      have hdisj_w : Disjoint
          (Finset.univ.filter fun i : Fin n => i < y ∧ c ≤ w i)
          (Finset.univ.filter fun i : Fin n => y ≤ i ∧ i ≤ r ∧ val < w i) := by
        rw [Finset.disjoint_left]
        intro i hi₁ hi₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        exact absurd (lt_of_lt_of_le hi₁.1 hi₂.1) (lt_irrefl _)
      have hy_not : y ∉ (Finset.univ.filter fun i : Fin n => i < y ∧ c ≤ w i) ∪
          (Finset.univ.filter fun i : Fin n => y ≤ i ∧ i ≤ r ∧ val < w i) := by
        simp [y]
      have hcard_w :
          (Finset.univ.filter fun i : Fin n => i < y ∧ c ≤ w i).card +
          (Finset.univ.filter fun i : Fin n => y ≤ i ∧ i ≤ r ∧ val < w i).card + 1 ≤
          rankCount w r c := by
        rw [rankCount, ← Finset.card_union_of_disjoint hdisj_w,
          ← Finset.card_insert_of_notMem hy_not]
        exact Finset.card_le_card hsub_w
      -- Compare the i < y pieces using RankLe u w (at y - 1 if y > 0, or 0 = 0 if y = 0).
      have hleft_le : (Finset.univ.filter fun i : Fin n => i < y ∧ c ≤ u i).card ≤
          (Finset.univ.filter fun i : Fin n => i < y ∧ c ≤ w i).card := by
        by_cases hy0 : y.val = 0
        · have h0 : ∀ i : Fin n, ¬ (i < y) := fun i hi => by
            have : i.val < y.val := hi
            omega
          simp [h0]
        · let ypred : Fin n := ⟨y.val - 1, by omega⟩
          have hiff : ∀ i : Fin n, i < y ↔ i ≤ ypred := by
            intro i
            simp only [Fin.lt_def, Fin.le_def, ypred]
            omega
          have hu_eq : (Finset.univ.filter fun i : Fin n => i < y ∧ c ≤ u i) =
              Finset.univ.filter fun i : Fin n => i ≤ ypred ∧ c ≤ u i := by
            ext i; simp [hiff]
          have hw_eq : (Finset.univ.filter fun i : Fin n => i < y ∧ c ≤ w i) =
              Finset.univ.filter fun i : Fin n => i ≤ ypred ∧ c ≤ w i := by
            ext i; simp [hiff]
          rw [hu_eq, hw_eq]
          exact hle ypred c
      rw [← hmid_eq] at hcard_w
      omega
    · rw [ite_eq_right hbox, add_zero]
      exact hle r c

lemma bruhatLe_of_rankLe {n : ℕ} {u w : Equiv.Perm (Fin n)} (h : RankLe u w) : BruhatLe u w := by
  -- Strong induction on the rank deficit ∑ r, ∑ c, (rankCount w r c - rankCount u r c).
  let deficit : Equiv.Perm (Fin n) → ℕ :=
    fun z => ∑ r : Fin n, ∑ c : Fin n, (rankCount w r c - rankCount z r c)
  suffices ∀ d : ℕ, ∀ z : Equiv.Perm (Fin n), RankLe z w → deficit z ≤ d → BruhatLe z w from
    this (deficit u) u h le_rfl
  intro d
  induction d with
  | zero =>
    intro z hle hdef
    by_cases hzw : z = w
    · subst hzw; exact bruhatLe_refl z
    · obtain ⟨a, b, hcov, hle'⟩ := exists_cover_of_rankLe_ne hle hzw
      have hlt_ab : rankCount z a (z b) < rankCount (z * Equiv.swap a b) a (z b) := by
        rw [rankCount_swap_of_lt z hcov.1 hcov.2.1 a (z b),
          ite_eq_left ⟨le_rfl, hcov.1, hcov.2.1, le_rfl⟩]
        omega
      have hpos : 0 < rankCount w a (z b) - rankCount z a (z b) := by
        have := hle' a (z b)
        omega
      have hge : rankCount w a (z b) - rankCount z a (z b) ≤ deficit z := by
        refine le_trans ?_ (Finset.single_le_sum (f := fun r => ∑ c : Fin n,
          (rankCount w r c - rankCount z r c)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
        exact Finset.single_le_sum (f := fun c => rankCount w a c - rankCount z a c)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (z b))
      omega
  | succ d ih =>
    intro z hle hdef
    by_cases hzw : z = w
    · subst hzw; exact bruhatLe_refl z
    · obtain ⟨a, b, hcov, hle'⟩ := exists_cover_of_rankLe_ne hle hzw
      have hcov_le : RankLe z (z * Equiv.swap a b) := rankLe_of_bruhatCoverStep hcov
      have hstrict : deficit (z * Equiv.swap a b) < deficit z := by
        refine Finset.sum_lt_sum ?_ ⟨a, Finset.mem_univ a, ?_⟩
        · intro r _
          refine Finset.sum_le_sum fun c _ => ?_
          have h1 := hcov_le r c
          omega
        · refine Finset.sum_lt_sum ?_ ⟨z b, Finset.mem_univ (z b), ?_⟩
          · intro c _
            have h1 := hcov_le a c
            omega
          · have h1 : rankCount (z * Equiv.swap a b) a (z b) = rankCount z a (z b) + 1 := by
              rw [rankCount_swap_of_lt z hcov.1 hcov.2.1 a (z b),
                ite_eq_left ⟨le_rfl, hcov.1, hcov.2.1, le_rfl⟩]
            have h2 := hle' a (z b)
            omega
      have hrest : BruhatLe (z * Equiv.swap a b) w := ih (z * Equiv.swap a b) hle' (by omega)
      exact ⟨.cons a b hcov hrest.some⟩

/-- **Ehresmann's Criterion**: cover-generated strong Bruhat order equals the rank-matrix order. -/
theorem bruhatLe_iff_rankLe {n : ℕ} {u w : Equiv.Perm (Fin n)} :
    BruhatLe u w ↔ RankLe u w :=
  ⟨rankLe_of_bruhatLe, bruhatLe_of_rankLe⟩

end EhresmannCriterion

section ReversalSymmetries

/-- Left-multiplication by the longest element `w₀ = Fin.revPerm` (reverses values). -/
def revLeft {n : ℕ} (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm * w

/-- Conjugation by `w₀ = Fin.revPerm` (reverse-complement: reverses both positions and values). -/
def revConj {n : ℕ} (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm * w * Fin.revPerm

@[simp] lemma revLeft_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    revLeft w i = (w i).rev := rfl

@[simp] lemma revLeft_revLeft {n : ℕ} (w : Equiv.Perm (Fin n)) :
    revLeft (revLeft w) = w := by
  ext i; simp

@[simp] lemma revConj_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    revConj w i = (w i.rev).rev := rfl

@[simp] lemma revConj_revConj {n : ℕ} (w : Equiv.Perm (Fin n)) :
    revConj (revConj w) = w := by
  ext i; simp

lemma bruhatCoverStep_revLeft_iff {n : ℕ} {u v : Equiv.Perm (Fin n)} {a b : Fin n} :
    BruhatCoverStep (revLeft v) (revLeft u) a b ↔ BruhatCoverStep u v a b := by
  constructor <;> rintro ⟨hab, hval, hmid, hv⟩
  · have hv' : v = u * Equiv.swap a b := by
      have h1 : u = v * Equiv.swap a b := by
        have hrev : Fin.revPerm * Fin.revPerm = (1 : Equiv.Perm (Fin n)) :=
          Equiv.ext fun i => by simp
        have := congrArg (fun g => Fin.revPerm * g) hv
        simpa [revLeft, ← mul_assoc, hrev] using this
      rw [h1, mul_assoc, Equiv.swap_mul_self, mul_one]
    refine ⟨hab, ?_, ?_, hv'⟩
    · have := hval
      simp only [revLeft_apply, Fin.rev_lt_rev, hv', Equiv.Perm.mul_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right] at this
      exact this
    · intro c hac hcb ⟨h1, h2⟩
      apply hmid c hac hcb
      simp only [revLeft_apply, Fin.rev_lt_rev, hv', Equiv.Perm.mul_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (ne_of_gt hac) (ne_of_lt hcb)]
      exact ⟨h2, h1⟩
  · have hv' : revLeft u = revLeft v * Equiv.swap a b := by
      rw [hv, revLeft, revLeft, mul_assoc, mul_assoc, Equiv.swap_mul_self, mul_one]
    refine ⟨hab, ?_, ?_, hv'⟩
    · simp only [revLeft_apply, Fin.rev_lt_rev, hv, Equiv.Perm.mul_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact hval
    · intro c hac hcb ⟨h1, h2⟩
      apply hmid c hac hcb
      simp only [revLeft_apply, Fin.rev_lt_rev, hv, Equiv.Perm.mul_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (ne_of_gt hac) (ne_of_lt hcb)] at h1 h2
      exact ⟨h2, h1⟩

lemma bruhatCoverStep_revConj_iff {n : ℕ} {u v : Equiv.Perm (Fin n)} {a b : Fin n} :
    BruhatCoverStep (revConj u) (revConj v) b.rev a.rev ↔ BruhatCoverStep u v a b := by
  have hswap_conj : ∀ (x y : Fin n),
      Fin.revPerm * Equiv.swap x y * Fin.revPerm = Equiv.swap x.rev y.rev := by
    intro x y
    ext i
    simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply]
    by_cases h1 : i = x.rev
    · subst h1; simp
    · by_cases h2 : i = y.rev
      · subst h2; simp
      · have h1' : i.rev ≠ x := fun heq => h1 (by simpa using congrArg Fin.rev heq)
        have h2' : i.rev ≠ y := fun heq => h2 (by simpa using congrArg Fin.rev heq)
        rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2, Fin.rev_rev]
  constructor <;> rintro ⟨hab, hval, hmid, hv⟩
  · have hab' : a < b := by simpa using hab
    have hval' : u a < u b := by simpa [revConj_apply] using hval
    have hv' : v = u * Equiv.swap a b := by
      have h1 : revConj (revConj v) = revConj (revConj u * Equiv.swap b.rev a.rev) := by
        rw [hv]
      rw [revConj_revConj] at h1
      rw [h1]
      ext i
      simp only [revConj_apply, Equiv.Perm.mul_apply, Fin.rev_rev]
      rw [← Equiv.swap_comm a.rev b.rev]
      have := congrArg (fun g : Equiv.Perm (Fin n) => g i) (hswap_conj a.rev b.rev)
      simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev] at this
      simp [← this]
    refine ⟨hab', hval', ?_, hv'⟩
    intro c hac hcb ⟨h1, h2⟩
    apply hmid c.rev (Fin.rev_lt_rev.mpr hcb) (Fin.rev_lt_rev.mpr hac)
    simp only [revConj_apply, Fin.rev_rev, Fin.rev_lt_rev]
    exact ⟨h2, h1⟩
  · refine ⟨Fin.rev_lt_rev.mpr hab, ?_, ?_, ?_⟩
    · simp only [revConj_apply, Fin.rev_rev, Fin.rev_lt_rev]
      exact hval
    · intro c hbc hca ⟨h1, h2⟩
      apply hmid c.rev
        (by simpa [Fin.rev_rev] using Fin.rev_lt_rev.mpr hca)
        (by simpa [Fin.rev_rev] using Fin.rev_lt_rev.mpr hbc)
      simp only [revConj_apply, Fin.rev_rev, Fin.rev_lt_rev] at h1 h2
      exact ⟨h2, h1⟩
    · rw [hv, revConj, revConj]
      ext i
      simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply]
      rw [Equiv.swap_comm b.rev a.rev]
      have := congrArg (fun g : Equiv.Perm (Fin n) => g i) (hswap_conj a b)
      simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply] at this
      have h2 := congrArg Fin.rev this
      simp only [Fin.rev_rev] at h2
      rw [← h2]

/-- Reverse a saturated chain under left-multiplication by `w₀`, preserving the exact swap multiset. -/
def SaturatedChain.revLeft {n : ℕ} : ∀ {u w : Equiv.Perm (Fin n)},
    SaturatedChain u w → SaturatedChain (PostnikovStanley.revLeft w) (PostnikovStanley.revLeft u)
  | _, _, .nil w => .nil (PostnikovStanley.revLeft w)
  | _, _, .cons a b h rest =>
    rest.revLeft.append (.cons a b (bruhatCoverStep_revLeft_iff.mpr h) (.nil _))

lemma SaturatedChain.steps_revLeft {n : ℕ} {u w : Equiv.Perm (Fin n)} (C : SaturatedChain u w) :
    C.revLeft.steps = C.steps.reverse := by
  induction C with
  | nil _ => rfl
  | cons a b h rest ih =>
    simp [SaturatedChain.revLeft, SaturatedChain.steps_append, SaturatedChain.steps, ih]

/-- Conjugate a saturated chain by `w₀` (reverse-complement), mapping `(a, b) ↦ (b.rev, a.rev)`. -/
def SaturatedChain.revConj {n : ℕ} : ∀ {u w : Equiv.Perm (Fin n)},
    SaturatedChain u w → SaturatedChain (PostnikovStanley.revConj u) (PostnikovStanley.revConj w)
  | _, _, .nil w => .nil (PostnikovStanley.revConj w)
  | _, _, .cons a b h rest =>
    .cons b.rev a.rev (bruhatCoverStep_revConj_iff.mpr h) rest.revConj

lemma SaturatedChain.steps_revConj {n : ℕ} {u w : Equiv.Perm (Fin n)} (C : SaturatedChain u w) :
    C.revConj.steps = C.steps.map (fun p => (p.2.rev, p.1.rev)) := by
  induction C with
  | nil _ => rfl
  | cons a b h rest ih =>
    simp [SaturatedChain.revConj, SaturatedChain.steps, ih]

lemma bruhatLe_revLeft_iff {n : ℕ} {u w : Equiv.Perm (Fin n)} :
    BruhatLe (revLeft w) (revLeft u) ↔ BruhatLe u w := by
  constructor <;> rintro ⟨C⟩
  · have C' := C.revLeft
    rw [revLeft_revLeft, revLeft_revLeft] at C'
    exact ⟨C'⟩
  · exact ⟨C.revLeft⟩

lemma bruhatLe_revConj_iff {n : ℕ} {u w : Equiv.Perm (Fin n)} :
    BruhatLe (revConj u) (revConj w) ↔ BruhatLe u w := by
  constructor <;> rintro ⟨C⟩
  · have C' := C.revConj
    rw [revConj_revConj, revConj_revConj] at C'
    exact ⟨C'⟩
  · exact ⟨C.revConj⟩

end ReversalSymmetries

end PostnikovStanley

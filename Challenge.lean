module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Single-Chain Newton Polytopes of Postnikov–Stanley Polynomials

For permutations `u ≤ w` in strong Bruhat order on `S_n` (`Equiv.Perm (Fin n)`), let
`k = ℓ(w) - ℓ(u)` be the Bruhat length (`invCount w - invCount u`). Each Bruhat cover step
`x ⋖ x * swap a b` (`a < b`) carries the linear edge label `∑_{a ≤ c < b} X_c` in
`MvPolynomial (Fin (n - 1)) ℚ`, and the **Postnikov–Stanley polynomial** is

  `D_u^w = (1 / k!) ∑_{C ∈ C(u, w)} ∏_{e ∈ C} α_e`,

summed over all saturated chains `C` from `u` to `w` in strong Bruhat order.

Two formulations of the **Single-Chain Newton Polytope (SCNP)** property are stated:
- `HasSCNP u w`: some saturated chain `C` satisfies
  `newtonPolytope (chainWeight C) = newtonPolytope (postnikovStanleyPoly u w)` in `ℝ^(n-1)`.
- `HasSupportSCNP u w` (An–Tung–Zhang, Def. 3.1; Shah, Def. 1.3): some saturated chain `C`
  satisfies `(chainWeight C).support = (postnikovStanleyPoly u w).support`.

This challenge states six theorems:
1–4. The all-`n` "if" directions of the two halves of Conjecture 6.2 of An–Tung–Zhang
     (`doi:10.5802/alco.450`, `arXiv:2411.16654`; labelled (a) and (b) in Shah,
     `arXiv:2611.37903v1`, Conjecture 1.1; Conjecture 5.2 in `arXiv:2411.16654v1`), under both
     `HasSCNP` and `HasSupportSCNP`:
     - `exists_not_hasSCNP_of_contains_4231`, `exists_not_hasSupportSCNP_of_contains_4231`
     - `exists_not_hasSCNP_of_contains_1324`, `exists_not_hasSupportSCNP_of_contains_1324`
5–6. Frozen single-entry insertion SCNP inheritance (a partial result toward Shah,
     `arXiv:2611.37903v1`, Open Problem 1), under both `HasSCNP` and `HasSupportSCNP`:
     - `bruhatLe_and_not_hasSCNP_of_frozen_insert`
     - `bruhatLe_and_not_hasSupportSCNP_of_frozen_insert`
-/

set_option autoImplicit false

@[expose] public section

namespace PostnikovStanley

open scoped BigOperators

/-- Number of inversions of `w : Equiv.Perm (Fin n)`: pairs `(i, j)` with `i < j` and `w j < w i`. -/
def invCount {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1).card

/-- `BruhatCoverStep u v a b` means `v = u * swap a b` is a Bruhat cover of `u` swapping positions
`a < b` with `u a < u b` and no intermediate position `c ∈ (a, b)` having `u a < u c < u b`. -/
def BruhatCoverStep {n : ℕ} (u v : Equiv.Perm (Fin n)) (a b : Fin n) : Prop :=
  a < b ∧ u a < u b ∧
    (∀ c : Fin n, a < c → c < b → ¬ (u a < u c ∧ u c < u b)) ∧
    v = u * Equiv.swap a b

/-- A saturated chain `u = u₀ ⋖ u₁ ⋖ ⋯ ⋖ u_k = w` in strong Bruhat order on `Equiv.Perm (Fin n)`. -/
inductive SaturatedChain {n : ℕ} : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Type where
  | nil (w : Equiv.Perm (Fin n)) : SaturatedChain w w
  | cons {u v w : Equiv.Perm (Fin n)} (a b : Fin n)
      (h : BruhatCoverStep u v a b) (rest : SaturatedChain v w) : SaturatedChain u w

/-- Cover-generated strong Bruhat order: `u ≤ w` iff there is a saturated chain from `u` to `w`. -/
def BruhatLe {n : ℕ} (u w : Equiv.Perm (Fin n)) : Prop :=
  Nonempty (SaturatedChain u w)

namespace SaturatedChain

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

/-- Edge label `∑_{a ≤ c < b} X_c` associated to a Bruhat cover swapping positions `a < b`. -/
noncomputable def stepLabel {n : ℕ} (a b : Fin n) : MvPolynomial (Fin (n - 1)) ℚ :=
  ∑ c ∈ Finset.univ.filter (fun c : Fin (n - 1) => a.1 ≤ c.1 ∧ c.1 < b.1), MvPolynomial.X c

/-- Product of edge labels along a saturated chain in strong Bruhat order. -/
noncomputable def chainWeight {n : ℕ} : ∀ {u w : Equiv.Perm (Fin n)},
    SaturatedChain u w → MvPolynomial (Fin (n - 1)) ℚ
  | _, _, .nil _ => 1
  | _, _, .cons a b _ rest => stepLabel a b * chainWeight rest

/-- The Postnikov–Stanley polynomial `D_u^w(x₁, ..., x_{n-1}) = (1 / k!) ∑_C chainWeight C`,
where `k = invCount w - invCount u` is the Bruhat length of `[u, w]`. -/
noncomputable def postnikovStanleyPoly {n : ℕ} (u w : Equiv.Perm (Fin n)) :
    MvPolynomial (Fin (n - 1)) ℚ :=
  (((invCount w - invCount u).factorial : ℚ)⁻¹) •
    ∑ C : SaturatedChain u w, chainWeight C

/-- Embed a monomial exponent vector `d : Fin m →₀ ℕ` as a lattice point in `ℝ^m`. -/
def exponentToReal {m : ℕ} (d : Fin m →₀ ℕ) : Fin m → ℝ :=
  fun i => (d i : ℝ)

/-- The Newton polytope of `f ∈ ℚ[x₁, ..., x_m]`, defined as the convex hull in `ℝ^m` of its
monomial support. -/
def newtonPolytope {m : ℕ} (f : MvPolynomial (Fin m) ℚ) : Set (Fin m → ℝ) :=
  convexHull ℝ (exponentToReal '' (f.support : Set (Fin m →₀ ℕ)))

/-- A Bruhat interval `[u, w]` has a **Single-Chain Newton Polytope (SCNP)** in the real convex-hull
formulation if some saturated chain `C : SaturatedChain u w` achieves
`newtonPolytope (chainWeight C) = newtonPolytope D_u^w`. -/
def HasSCNP {n : ℕ} (u w : Equiv.Perm (Fin n)) : Prop :=
  ∃ C : SaturatedChain u w,
    newtonPolytope (chainWeight C) = newtonPolytope (postnikovStanleyPoly u w)

/-- Support-equality formulation of **SCNP** (An–Tung–Zhang, Def. 3.1; Shah, Def. 1.3):
some saturated chain `C : SaturatedChain u w` realizes the full monomial support
`(chainWeight C).support = (postnikovStanleyPoly u w).support`. -/
def HasSupportSCNP {n : ℕ} (u w : Equiv.Perm (Fin n)) : Prop :=
  ∃ C : SaturatedChain u w,
    (chainWeight C).support = (postnikovStanleyPoly u w).support

/-- Standard permutation pattern containment: `w ∈ S_n` contains `π ∈ S_k` if there is a strictly
increasing sequence of positions `e : Fin k ↪o Fin n` on which `w ∘ e` has the same relative order
as `π`. -/
def ContainsPattern {n k : ℕ} (w : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin k)) : Prop :=
  ∃ e : Fin k ↪o Fin n, ∀ i j : Fin k, w (e i) < w (e j) ↔ π i < π j

/-- The permutation `4231` in `S_4` (0-indexed: `0 ↦ 3, 1 ↦ 1, 2 ↦ 2, 3 ↦ 0`). -/
def pattern4231 : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) (3 : Fin 4)

/-- The permutation `1324` in `S_4` (0-indexed: `0 ↦ 0, 1 ↦ 2, 2 ↦ 1, 3 ↦ 3`). -/
def pattern1324 : Equiv.Perm (Fin 4) :=
  Equiv.swap (1 : Fin 4) (2 : Fin 4)

/-- Number of entries strictly left of position `q` whose value is strictly greater than `u q`. -/
def leftGreaterCount {n : ℕ} (u : Equiv.Perm (Fin n)) (q : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => i < q ∧ u q < u i).card

/-- Predecessor index in `Fin k` for `x : Fin (k + 1)` with `x ≠ q`. -/
def predOfNe {k : ℕ} (q x : Fin (k + 1)) (h : x ≠ q) : Fin k :=
  if hlt : x.1 < q.1 then ⟨x.1, by have := q.2; omega⟩
  else ⟨x.1 - 1, by
    have hx : x.1 ≠ q.1 := fun heq => h (Fin.ext heq)
    have := x.2
    omega⟩

/-- Insert value `v` at position `q` into a permutation `σ ∈ S_k`, producing a permutation in
`S_{k+1}` sending `q ↦ v` and `q.succAbove i ↦ v.succAbove (σ i)`. -/
def insertPerm {k : ℕ} (q v : Fin (k + 1)) (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun x := if h : x = q then v else v.succAbove (σ (predOfNe q x h))
  invFun y := if h : y = v then q else q.succAbove (σ.symm (predOfNe v y h))
  left_inv x := by
    have hsp : ∀ (a z : Fin (k + 1)) (hz : z ≠ a), a.succAbove (predOfNe a z hz) = z := by
      intro a z hz
      apply Fin.ext
      unfold predOfNe
      by_cases hlt : z.1 < a.1
      · rw [dite_eq_left hlt]
        have hlt' : (⟨z.1, by have := a.2; omega⟩ : Fin k).castSucc < a := hlt
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
        rfl
      · rw [dite_eq_right hlt]
        have hne : z.1 ≠ a.1 := fun heq => hz (Fin.ext heq)
        have hge : a ≤ (⟨z.1 - 1, by have := z.2; omega⟩ : Fin k).castSucc := by
          simp only [Fin.le_def, Fin.val_castSucc]; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hge]
        simp only [Fin.val_succ]; omega
    have hps : ∀ (a : Fin (k + 1)) (i : Fin k), predOfNe a (a.succAbove i) (a.succAbove_ne i) = i :=
      fun a i => Fin.succAbove_right_injective (hsp a (a.succAbove i) (a.succAbove_ne i))
    dsimp only
    by_cases h : x = q
    · subst h; simp
    · rw [dite_eq_right h, dite_eq_right (v.succAbove_ne _), hps, Equiv.symm_apply_apply, hsp]
  right_inv y := by
    have hsp : ∀ (a z : Fin (k + 1)) (hz : z ≠ a), a.succAbove (predOfNe a z hz) = z := by
      intro a z hz
      apply Fin.ext
      unfold predOfNe
      by_cases hlt : z.1 < a.1
      · rw [dite_eq_left hlt]
        have hlt' : (⟨z.1, by have := a.2; omega⟩ : Fin k).castSucc < a := hlt
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
        rfl
      · rw [dite_eq_right hlt]
        have hne : z.1 ≠ a.1 := fun heq => hz (Fin.ext heq)
        have hge : a ≤ (⟨z.1 - 1, by have := z.2; omega⟩ : Fin k).castSucc := by
          simp only [Fin.le_def, Fin.val_castSucc]; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hge]
        simp only [Fin.val_succ]; omega
    have hps : ∀ (a : Fin (k + 1)) (i : Fin k), predOfNe a (a.succAbove i) (a.succAbove_ne i) = i :=
      fun a i => Fin.succAbove_right_injective (hsp a (a.succAbove i) (a.succAbove_ne i))
    dsimp only
    by_cases h : y = v
    · subst h; simp
    · rw [dite_eq_right h, dite_eq_right (q.succAbove_ne _), hps, Equiv.apply_symm_apply, hsp]

/-- **4231 half of An–Tung–Zhang Conjecture 6.2, "if" direction** (labelled (b) in Shah
`arXiv:2611.37903v1`, Conjecture 1.1; Conjecture 5.2 in `arXiv:2411.16654v1`):
For every `n : ℕ` and every permutation `w ∈ S_n` containing the pattern `4231`, there exists
`u ≤ w` in strong Bruhat order such that `D_u^w` does not have a single-chain Newton polytope. -/
theorem exists_not_hasSCNP_of_contains_4231 {n : ℕ} {w : Equiv.Perm (Fin n)}
    (h4231 : ContainsPattern w pattern4231) :
    ∃ u : Equiv.Perm (Fin n), BruhatLe u w ∧ ¬ HasSCNP u w := by
  sorry

/-- **1324 half of An–Tung–Zhang Conjecture 6.2, "if" direction** (labelled (a) in Shah
`arXiv:2611.37903v1`, Conjecture 1.1; Conjecture 5.2 in `arXiv:2411.16654v1`):
For every `n : ℕ` and every permutation `u ∈ S_n` containing the pattern `1324`, there exists
`w ≥ u` in strong Bruhat order such that `D_u^w` does not have a single-chain Newton polytope. -/
theorem exists_not_hasSCNP_of_contains_1324 {n : ℕ} {u : Equiv.Perm (Fin n)}
    (h1324 : ContainsPattern u pattern1324) :
    ∃ w : Equiv.Perm (Fin n), BruhatLe u w ∧ ¬ HasSCNP u w := by
  sorry

/-- Direct corollary under the monomial-support equality definition `HasSupportSCNP`
(An–Tung–Zhang Def. 3.1; Shah Def. 1.3) for `4231`. -/
theorem exists_not_hasSupportSCNP_of_contains_4231 {n : ℕ} {w : Equiv.Perm (Fin n)}
    (h4231 : ContainsPattern w pattern4231) :
    ∃ u : Equiv.Perm (Fin n), BruhatLe u w ∧ ¬ HasSupportSCNP u w := by
  sorry

/-- Direct corollary under the monomial-support equality definition `HasSupportSCNP`
(An–Tung–Zhang Def. 3.1; Shah Def. 1.3) for `1324`. -/
theorem exists_not_hasSupportSCNP_of_contains_1324 {n : ℕ} {u : Equiv.Perm (Fin n)}
    (h1324 : ContainsPattern u pattern1324) :
    ∃ w : Equiv.Perm (Fin n), BruhatLe u w ∧ ¬ HasSupportSCNP u w := by
  sorry

/-- **Frozen Single-Entry Insertion SCNP Inheritance** (a partial result toward Shah,
`arXiv:2611.37903v1`, Open Problem 1):
if `σ ≤ π` fails `HasSCNP` and inserting value `v` at position `q` preserves `leftGreaterCount` at
`q`, then `insertPerm q v σ ≤ insertPerm q v π` in strong Bruhat order and also fails `HasSCNP`. -/
theorem bruhatLe_and_not_hasSCNP_of_frozen_insert {k : ℕ} (q v : Fin (k + 1))
    {σ π : Equiv.Perm (Fin k)} (hle : BruhatLe σ π)
    (hlg : leftGreaterCount (insertPerm q v σ) q = leftGreaterCount (insertPerm q v π) q)
    (hnot : ¬ HasSCNP σ π) :
    BruhatLe (insertPerm q v σ) (insertPerm q v π) ∧
      ¬ HasSCNP (insertPerm q v σ) (insertPerm q v π) := by
  sorry

/-- Same frozen single-entry insertion inheritance directly under the monomial-support equality
formulation `HasSupportSCNP` (An–Tung–Zhang Def. 3.1; Shah Def. 1.3). -/
theorem bruhatLe_and_not_hasSupportSCNP_of_frozen_insert {k : ℕ} (q v : Fin (k + 1))
    {σ π : Equiv.Perm (Fin k)} (hle : BruhatLe σ π)
    (hlg : leftGreaterCount (insertPerm q v σ) q = leftGreaterCount (insertPerm q v π) q)
    (hnot : ¬ HasSupportSCNP σ π) :
    BruhatLe (insertPerm q v σ) (insertPerm q v π) ∧
      ¬ HasSupportSCNP (insertPerm q v σ) (insertPerm q v π) := by
  sorry

end PostnikovStanley

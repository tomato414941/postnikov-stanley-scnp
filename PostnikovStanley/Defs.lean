module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Shared Core Definitions for Postnikov–Stanley Polynomials and SCNP

Core definitions for strong Bruhat order on `S_n`, saturated chains, Postnikov–Stanley polynomials
`D_u^w`, Newton polytopes, `HasSCNP`, `HasSupportSCNP`, pattern containment (`4231`, `1324`), and
single-entry permutation insertion `insertPerm`. Kept with minimal imports and proof-term-identical
declarations matching `Challenge.lean`.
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
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia hib]
    have hva : (x * Equiv.swap a b) a = x b := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    have hvb : (x * Equiv.swap a b) b = x a := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    show (∑ i : Fin n, i.1 * ((x * Equiv.swap a b) i).1) < ∑ i : Fin n, i.1 * (x i).1
    rw [hsplit (fun i => i.1 * ((x * Equiv.swap a b) i).1),
      hsplit (fun i => i.1 * (x i).1), hrest, hva, hvb]
    have hd1 : b.1 = a.1 + (b.1 - a.1) := (Nat.add_sub_of_le (Nat.le_of_lt hab)).symm
    have hd2 : (x b).1 = (x a).1 + ((x b).1 - (x a).1) :=
      (Nat.add_sub_of_le (Nat.le_of_lt hxy)).symm
    have hpos : 0 < (b.1 - a.1) * ((x b).1 - (x a).1) :=
      Nat.mul_pos (Nat.sub_pos_of_lt hab) (Nat.sub_pos_of_lt hxy)
    have hlt : a.1 * (x b).1 + b.1 * (x a).1 < a.1 * (x a).1 + b.1 * (x b).1 := by
      rw [hd1, hd2, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have heq :
          a.1 * (x a).1 +
              (a.1 * (x a).1 + a.1 * ((x b).1 - (x a).1) +
                ((b.1 - a.1) * (x a).1 + (b.1 - a.1) * ((x b).1 - (x a).1))) =
          (a.1 * (x a).1 + a.1 * ((x b).1 - (x a).1) +
              (a.1 * (x a).1 + (b.1 - a.1) * (x a).1)) +
            (b.1 - a.1) * ((x b).1 - (x a).1) := by
        rw [Nat.add_left_comm (a.1 * (x a).1) (a.1 * (x a).1 + a.1 * ((x b).1 - (x a).1)),
          ← Nat.add_assoc (a.1 * (x a).1) ((b.1 - a.1) * (x a).1),
          ← Nat.add_assoc (a.1 * (x a).1 + a.1 * ((x b).1 - (x a).1))]
      rw [heq]
      exact Nat.lt_add_of_pos_right hpos
    exact Nat.add_lt_add_right hlt _
  let toSteps : ∀ {x y : Equiv.Perm (Fin n)}, SaturatedChain x y → List (Fin n × Fin n) :=
    fun C => SaturatedChain.rec (motive := fun _ _ _ => List (Fin n × Fin n))
      (fun _ => []) (fun a b _ _ ih => (a, b) :: ih) C
  have hlen : ∀ {x y : Equiv.Perm (Fin n)} (C : SaturatedChain x y),
      (toSteps C).length + Φ y ≤ Φ x := by
    intro x y C
    induction C with
    | nil z => exact Nat.le_of_eq (Nat.zero_add (Φ z))
    | cons a b h rest ih =>
      have hstep := hΦ h
      change (toSteps rest).length + 1 + Φ _ ≤ Φ _
      rw [Nat.add_right_comm]
      exact Nat.le_trans (Nat.add_le_add_right ih 1) hstep
  have hinj : ∀ {x y : Equiv.Perm (Fin n)} (C₁ C₂ : SaturatedChain x y),
      toSteps C₁ = toSteps C₂ → C₁ = C₂ := by
    intro x y C₁ C₂ h
    induction C₁ with
    | nil _ =>
      cases C₂ with
      | nil _ => rfl
      | cons _ _ _ _ =>
        change [] = _ :: _ at h
        cases h
    | cons a₁ b₁ h₁ rest₁ ih =>
      cases C₂ with
      | nil _ =>
        change _ :: _ = [] at h
        cases h
      | cons a₂ b₂ h₂ rest₂ =>
        change (a₁, b₁) :: toSteps rest₁ = (a₂, b₂) :: toSteps rest₂ at h
        have hpair : (a₁, b₁) = (a₂, b₂) := List.cons.inj h |>.1
        have hrest : toSteps rest₁ = toSteps rest₂ := List.cons.inj h |>.2
        have ha : a₁ = a₂ := congrArg Prod.fst hpair
        have hb : b₁ = b₂ := congrArg Prod.snd hpair
        subst ha
        subst hb
        have hv : _ = _ := h₁.2.2.2.trans h₂.2.2.2.symm
        subst hv
        have hr := ih rest₂ hrest
        subst hr
        rfl
  let f : SaturatedChain u w → Σ k : Fin (Φ u + 1), Fin k.1 → Fin n × Fin n :=
    fun C => ⟨⟨(toSteps C).length, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) (hlen C))⟩,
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

/-- Insert value `v` at position `q` into a permutation `σ ∈ S_k`, producing a permutation in
`S_{k+1}` sending `q ↦ v` and `q.succAbove i ↦ v.succAbove (σ i)`. -/
def insertPerm {k : ℕ} (q v : Fin (k + 1)) (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) :=
  (finSuccEquiv' q).trans ((Equiv.optionCongr σ).trans (finSuccEquiv' v).symm)

end PostnikovStanley

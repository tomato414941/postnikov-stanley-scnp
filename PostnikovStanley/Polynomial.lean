module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import PostnikovStanley.Bruhat

/-!
# Postnikov–Stanley Polynomials, Newton Polytopes, and the Two-Window Obstruction

This file defines:
- the edge label `stepLabel a b = ∑_{a ≤ c < b} X_c` in `MvPolynomial (Fin (n - 1)) ℚ`,
- the chain weight `chainWeight C` and Postnikov–Stanley polynomial `postnikovStanleyPoly u w`,
- the Newton polytope `newtonPolytope` in `Fin (n - 1) → ℝ` as the real convex hull of the
  exponent vectors in the polynomial's support,
- the Single-Chain Newton Polytope property in both the real convex-hull formulation `HasSCNP u w`
  and the monomial-support equality formulation `HasSupportSCNP u w` (An–Tung–Zhang Def. 3.1;
  Shah Def. 1.3), together with the implication `hasSCNP_of_hasSupportSCNP`,
- the **Two-Window Obstruction** (`not_hasSCNP_of_two_windows`): a linear-functional criterion
  proving `¬ HasSCNP u w` directly from two witness chains and a universal lower bound on the sum
  of two window counts across all saturated chains in `[u, w]`,
- left-reversal symmetry `hasSCNP_revLeft_iff` and `hasSupportSCNP_revLeft_iff`
  (Shah, `arXiv:2611.37903v1`, Lemma 2.3).
-/

set_option autoImplicit false

@[expose] public section

namespace PostnikovStanley

open scoped BigOperators

section Definitions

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

theorem hasSCNP_of_hasSupportSCNP {n : ℕ} {u w : Equiv.Perm (Fin n)}
    (h : HasSupportSCNP u w) : HasSCNP u w := by
  rcases h with ⟨C, hsupp⟩
  exact ⟨C, by simp only [newtonPolytope, hsupp]⟩

theorem not_hasSupportSCNP_of_not_hasSCNP {n : ℕ} {u w : Equiv.Perm (Fin n)}
    (h : ¬ HasSCNP u w) : ¬ HasSupportSCNP u w :=
  fun h' => h (hasSCNP_of_hasSupportSCNP h')

/-- Number of cover steps `(a, b)` in a saturated chain `C` completely contained in the half-open
variable window `[lo, hi)`, i.e., satisfying `lo ≤ a.1 ∧ b.1 ≤ hi`. -/
def windowCount {n : ℕ} (lo hi : ℕ) : ∀ {u w : Equiv.Perm (Fin n)}, SaturatedChain u w → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons a b _ rest => (if lo ≤ a.1 ∧ b.1 ≤ hi then 1 else 0) + windowCount lo hi rest

/-- Sum of exponents of `d` over variables `c : Fin (n - 1)` with `lo ≤ c.1 ∧ c.1 < hi`. -/
def windowSum {n : ℕ} (lo hi : ℕ) (d : Fin (n - 1) →₀ ℕ) : ℕ :=
  ∑ c ∈ Finset.univ.filter (fun c : Fin (n - 1) => lo ≤ c.1 ∧ c.1 < hi), d c

end Definitions

section NonnegativityAndSupport

lemma chainWeight_eq_list_prod {n : ℕ} {u w : Equiv.Perm (Fin n)} (C : SaturatedChain u w) :
    chainWeight C = (C.steps.map fun p => stepLabel p.1 p.2).prod := by
  induction C with
  | nil _ => rfl
  | cons a b h rest ih => simp [chainWeight, SaturatedChain.steps, ih]

lemma windowCount_eq_steps_countP {n : ℕ} (lo hi : ℕ) {u w : Equiv.Perm (Fin n)}
    (C : SaturatedChain u w) :
    windowCount lo hi C = C.steps.countP (fun p => decide (lo ≤ p.1.1 ∧ p.2.1 ≤ hi)) := by
  induction C with
  | nil _ => rfl
  | cons a b h rest ih =>
    simp only [windowCount, SaturatedChain.steps, List.countP_cons, ih]
    by_cases hcond : lo ≤ a.1 ∧ b.1 ≤ hi <;> simp [hcond, Nat.add_comm]

lemma windowCount_append {n : ℕ} (lo hi : ℕ) {u v w : Equiv.Perm (Fin n)}
    (C₁ : SaturatedChain u v) (C₂ : SaturatedChain v w) :
    windowCount lo hi (C₁.append C₂) = windowCount lo hi C₁ + windowCount lo hi C₂ := by
  simp [windowCount_eq_steps_countP, SaturatedChain.steps_append, List.countP_append]

lemma stepLabel_coeff_nonneg {n : ℕ} (a b : Fin n) (d : Fin (n - 1) →₀ ℕ) :
    0 ≤ (stepLabel a b).coeff d := by
  rw [stepLabel, MvPolynomial.coeff_sum]
  refine Finset.sum_nonneg fun c _ => ?_
  rw [MvPolynomial.coeff_X]
  split_ifs <;> norm_num

lemma coeff_mul_nonneg {σ : Type*} [DecidableEq σ] {f g : MvPolynomial σ ℚ}
    (hf : ∀ d, 0 ≤ f.coeff d) (hg : ∀ d, 0 ≤ g.coeff d) (d : σ →₀ ℕ) :
    0 ≤ (f * g).coeff d := by
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hf x.1) (hg x.2)

lemma chainWeight_coeff_nonneg {n : ℕ} {u w : Equiv.Perm (Fin n)}
    (C : SaturatedChain u w) (d : Fin (n - 1) →₀ ℕ) :
    0 ≤ (chainWeight C).coeff d := by
  induction C generalizing d with
  | nil _ =>
    simp only [chainWeight, MvPolynomial.coeff_one]
    split_ifs <;> norm_num
  | cons a b _ rest ih =>
    exact coeff_mul_nonneg (stepLabel_coeff_nonneg a b) ih d

lemma add_mem_support_mul_of_nonneg {σ : Type*} [DecidableEq σ] {f g : MvPolynomial σ ℚ}
    (hf : ∀ d, 0 ≤ f.coeff d) (hg : ∀ d, 0 ≤ g.coeff d)
    {d₁ d₂ : σ →₀ ℕ} (h₁ : d₁ ∈ f.support) (h₂ : d₂ ∈ g.support) :
    d₁ + d₂ ∈ (f * g).support := by
  rw [MvPolynomial.mem_support_iff] at h₁ h₂ ⊢
  have h1pos : 0 < f.coeff d₁ := lt_of_le_of_ne (hf d₁) (Ne.symm h₁)
  have h2pos : 0 < g.coeff d₂ := lt_of_le_of_ne (hg d₂) (Ne.symm h₂)
  have hterm : 0 < f.coeff d₁ * g.coeff d₂ := mul_pos h1pos h2pos
  have hmem : (d₁, d₂) ∈ Finset.antidiagonal (d₁ + d₂) := Finset.mem_antidiagonal.mpr rfl
  have hle : f.coeff d₁ * g.coeff d₂ ≤ (f * g).coeff (d₁ + d₂) := by
    rw [MvPolynomial.coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have hrest : (0 : ℚ) ≤ ∑ x ∈ (Finset.antidiagonal (d₁ + d₂)).erase (d₁, d₂),
        f.coeff x.1 * g.coeff x.2 :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hf x.1) (hg x.2)
    linarith
  exact ne_of_gt (lt_of_lt_of_le hterm hle)

lemma exists_add_of_mem_support_mul {σ : Type*} [DecidableEq σ] {f g : MvPolynomial σ ℚ}
    {d : σ →₀ ℕ} (hd : d ∈ (f * g).support) :
    ∃ d₁ d₂ : σ →₀ ℕ, d₁ ∈ f.support ∧ d₂ ∈ g.support ∧ d₁ + d₂ = d := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
  obtain ⟨⟨d₁, d₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  refine ⟨d₁, d₂, ?_, ?_, Finset.mem_antidiagonal.mp hmem⟩
  · rw [MvPolynomial.mem_support_iff]; exact left_ne_zero_of_mul hne
  · rw [MvPolynomial.mem_support_iff]; exact right_ne_zero_of_mul hne

lemma single_mem_stepLabel_support {n : ℕ} {a b : Fin n} {c : Fin (n - 1)}
    (hac : a.1 ≤ c.1) (hcb : c.1 < b.1) :
    Finsupp.single c 1 ∈ (stepLabel a b).support := by
  rw [MvPolynomial.mem_support_iff, stepLabel, MvPolynomial.coeff_sum]
  have hmem : c ∈ Finset.univ.filter (fun c' : Fin (n - 1) => a.1 ≤ c'.1 ∧ c'.1 < b.1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac, hcb⟩
  have hge : (1 : ℚ) ≤ ∑ c' ∈ Finset.univ.filter (fun c' : Fin (n - 1) => a.1 ≤ c'.1 ∧ c'.1 < b.1),
      (MvPolynomial.X c' : MvPolynomial (Fin (n - 1)) ℚ).coeff (Finsupp.single c 1) := by
    have hsingle := Finset.single_le_sum
      (f := fun c' : Fin (n - 1) =>
        (MvPolynomial.X c' : MvPolynomial (Fin (n - 1)) ℚ).coeff (Finsupp.single c 1))
      (fun c' _ => by rw [MvPolynomial.coeff_X]; split_ifs <;> norm_num) hmem
    simpa [MvPolynomial.coeff_X] using hsingle
  exact ne_of_gt (lt_of_lt_of_le zero_lt_one hge)

lemma exists_of_mem_stepLabel_support {n : ℕ} {a b : Fin n} {d : Fin (n - 1) →₀ ℕ}
    (hd : d ∈ (stepLabel a b).support) :
    ∃ c : Fin (n - 1), a.1 ≤ c.1 ∧ c.1 < b.1 ∧ d = Finsupp.single c 1 := by
  rw [MvPolynomial.mem_support_iff, stepLabel, MvPolynomial.coeff_sum] at hd
  obtain ⟨c, hc, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hc' := (Finset.mem_filter.mp hc).2
  rw [MvPolynomial.coeff_X] at hne
  by_cases heq : Finsupp.single c 1 = d
  · exact ⟨c, hc'.1, hc'.2, heq.symm⟩
  · simp [heq] at hne

lemma chainWeight_support_subset_poly {n : ℕ} {u w : Equiv.Perm (Fin n)}
    (C : SaturatedChain u w) :
    (chainWeight C).support ⊆ (postnikovStanleyPoly u w).support := by
  intro d hd
  rw [MvPolynomial.mem_support_iff] at hd ⊢
  have hposC : 0 < (chainWeight C).coeff d :=
    lt_of_le_of_ne (chainWeight_coeff_nonneg C d) (Ne.symm hd)
  have hsum_pos : 0 < (∑ C' : SaturatedChain u w, chainWeight C').coeff d := by
    rw [MvPolynomial.coeff_sum]
    have hge := Finset.single_le_sum (f := fun C' : SaturatedChain u w => (chainWeight C').coeff d)
      (fun C' _ => chainWeight_coeff_nonneg C' d) (Finset.mem_univ C)
    exact lt_of_lt_of_le hposC hge
  have hfac_pos : (0 : ℚ) < (((invCount w - invCount u).factorial : ℚ)⁻¹) := by
    exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
  rw [postnikovStanleyPoly, MvPolynomial.coeff_smul, smul_eq_mul]
  exact ne_of_gt (mul_pos hfac_pos hsum_pos)

end NonnegativityAndSupport

section TwoWindowObstruction

lemma windowSum_add {n : ℕ} (lo hi : ℕ) (d₁ d₂ : Fin (n - 1) →₀ ℕ) :
    windowSum lo hi (d₁ + d₂) = windowSum lo hi d₁ + windowSum lo hi d₂ := by
  simp [windowSum, Finset.sum_add_distrib]

lemma windowSum_single {n : ℕ} (lo hi : ℕ) (c : Fin (n - 1)) :
    windowSum lo hi (Finsupp.single c 1) = if lo ≤ c.1 ∧ c.1 < hi then 1 else 0 := by
  rw [windowSum]
  by_cases h : lo ≤ c.1 ∧ c.1 < hi
  · rw [ite_eq_left h]
    have hmem : c ∈ Finset.univ.filter (fun c' : Fin (n - 1) => lo ≤ c'.1 ∧ c'.1 < hi) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hne; simp [Finsupp.single_eq_of_ne hne]
    · intro hnot; exact absurd hmem hnot
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun c' hc' => ?_
    have hne : c' ≠ c := fun heq => h (heq ▸ (Finset.mem_filter.mp hc').2)
    simp [Finsupp.single_eq_of_ne hne]

/-- Every monomial in `chainWeight C` has at least `windowCount lo hi C` total degree inside
the variable window `[lo, hi)`. -/
lemma windowCount_le_windowSum {n : ℕ} (lo hi : ℕ) {u w : Equiv.Perm (Fin n)}
    (C : SaturatedChain u w) {d : Fin (n - 1) →₀ ℕ} (hd : d ∈ (chainWeight C).support) :
    windowCount lo hi C ≤ windowSum lo hi d := by
  induction C generalizing d with
  | nil _ => simp [windowCount]
  | cons a b _ rest ih =>
    obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := exists_add_of_mem_support_mul hd
    obtain ⟨c, hac, hcb, rfl⟩ := exists_of_mem_stepLabel_support hd₁
    rw [windowSum_add, windowSum_single, windowCount]
    have hrest := ih hd₂
    by_cases hwin : lo ≤ a.1 ∧ b.1 ≤ hi
    · have hcwin : lo ≤ c.1 ∧ c.1 < hi := ⟨le_trans hwin.1 hac, lt_of_lt_of_le hcb hwin.2⟩
      rw [ite_eq_left hwin, ite_eq_left hcwin]
      omega
    · rw [ite_eq_right hwin]
      omega

/-- Every saturated chain `C` attains exact equality `windowSum lo hi d = windowCount lo hi C`
at some monomial `d ∈ (chainWeight C).support`. -/
lemma exists_mem_support_windowSum_eq {n : ℕ} (lo hi : ℕ) {u w : Equiv.Perm (Fin n)}
    (C : SaturatedChain u w) :
    ∃ d ∈ (chainWeight C).support, windowSum lo hi d = windowCount lo hi C := by
  induction C with
  | nil _ =>
    refine ⟨0, ?_, by simp [windowSum, windowCount]⟩
    simp [chainWeight]
  | cons a b h rest ih =>
    obtain ⟨d₂, hd₂, hsum₂⟩ := ih
    have hab : a.1 < b.1 := h.1
    have hb_lt : b.1 < n := b.2
    -- Pick a variable `c ∈ [a, b)` that lies in `[lo, hi)` iff `[a, b) ⊆ [lo, hi)`.
    have hpick : ∃ c : Fin (n - 1), a.1 ≤ c.1 ∧ c.1 < b.1 ∧
        ((lo ≤ c.1 ∧ c.1 < hi) ↔ (lo ≤ a.1 ∧ b.1 ≤ hi)) := by
      by_cases hwin : lo ≤ a.1 ∧ b.1 ≤ hi
      · exact ⟨⟨a.1, by omega⟩, le_rfl, hab,
          ⟨fun _ => hwin, fun _ => ⟨hwin.1, lt_of_lt_of_le hab hwin.2⟩⟩⟩
      · by_cases ha : a.1 < lo
        · refine ⟨⟨a.1, by omega⟩, le_rfl, hab, ?_⟩
          simp only [hwin, iff_false]
          intro ⟨h1, _⟩
          exact not_le.mpr ha h1
        · refine ⟨⟨b.1 - 1, by omega⟩, by change a.1 ≤ b.1 - 1; omega,
            by change b.1 - 1 < b.1; omega, ?_⟩
          simp only [hwin, iff_false]
          intro ⟨_, h2⟩
          change b.1 - 1 < hi at h2
          omega
    obtain ⟨c, hac, hcb, hiff⟩ := hpick
    refine ⟨Finsupp.single c 1 + d₂, ?_, ?_⟩
    · exact add_mem_support_mul_of_nonneg (stepLabel_coeff_nonneg a b)
        (chainWeight_coeff_nonneg rest) (single_mem_stepLabel_support hac hcb) hd₂
    · rw [windowSum_add, windowSum_single, windowCount, hsum₂]
      by_cases hwin : lo ≤ a.1 ∧ b.1 ≤ hi
      · rw [ite_eq_left (hiff.mpr hwin), ite_eq_left hwin]
      · rw [ite_eq_right (fun hc => hwin (hiff.mp hc)), ite_eq_right hwin]

/-- Linear lower bound on the real Newton polytope of `chainWeight C` along the window sum
functional `x ↦ ∑_{lo ≤ c < hi} x c`. -/
lemma windowCount_le_real_sum_of_mem_newtonPolytope {n : ℕ} (lo hi : ℕ)
    {u w : Equiv.Perm (Fin n)} (C : SaturatedChain u w)
    {x : Fin (n - 1) → ℝ} (hx : x ∈ newtonPolytope (chainWeight C)) :
    (windowCount lo hi C : ℝ) ≤
      ∑ c ∈ Finset.univ.filter (fun c : Fin (n - 1) => lo ≤ c.1 ∧ c.1 < hi), x c := by
  let W : Finset (Fin (n - 1)) :=
    Finset.univ.filter (fun c : Fin (n - 1) => lo ≤ c.1 ∧ c.1 < hi)
  let H : Set (Fin (n - 1) → ℝ) := {y | (windowCount lo hi C : ℝ) ≤ ∑ c ∈ W, y c}
  have hHconv : Convex ℝ H := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    show (windowCount lo hi C : ℝ) ≤ ∑ c ∈ W, (a • y₁ + b • y₂) c
    have hlin : ∑ c ∈ W, (a • y₁ + b • y₂) c =
        a * (∑ c ∈ W, y₁ c) + b * (∑ c ∈ W, y₂ c) := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hlin]
    nlinarith [show (windowCount lo hi C : ℝ) ≤ ∑ c ∈ W, y₁ c from hy₁,
               show (windowCount lo hi C : ℝ) ≤ ∑ c ∈ W, y₂ c from hy₂]
  have hsub : exponentToReal '' ((chainWeight C).support : Set (Fin (n - 1) →₀ ℕ)) ⊆ H := by
    rintro _ ⟨d, hd, rfl⟩
    show (windowCount lo hi C : ℝ) ≤ ∑ c ∈ W, (d c : ℝ)
    have hnat := windowCount_le_windowSum lo hi C (Finset.mem_coe.mp hd)
    have hcast : (windowSum lo hi d : ℝ) = ∑ c ∈ W, (d c : ℝ) := by
      simp [windowSum, W]
    rw [← hcast]
    exact_mod_cast hnat
  exact convexHull_min hsub hHconv hx

/-- **Master Two-Window Obstruction**: if two witness chains `C₁, C₂ : SaturatedChain u w` and two
variable windows `[lo₁, hi₁)`, `[lo₂, hi₂)` satisfy
`windowCount lo₁ hi₁ C₁ + windowCount lo₂ hi₂ C₂ < windowCount lo₁ hi₁ C + windowCount lo₂ hi₂ C`
for every saturated chain `C : SaturatedChain u w`, then `¬ HasSCNP u w`. -/
theorem not_hasSCNP_of_two_windows {n : ℕ} {u w : Equiv.Perm (Fin n)}
    (lo₁ hi₁ lo₂ hi₂ : ℕ) (C₁ C₂ : SaturatedChain u w)
    (hbound : ∀ C : SaturatedChain u w,
      windowCount lo₁ hi₁ C₁ + windowCount lo₂ hi₂ C₂ <
      windowCount lo₁ hi₁ C + windowCount lo₂ hi₂ C) :
    ¬ HasSCNP u w := by
  rintro ⟨C, hnewton⟩
  obtain ⟨d₁, hd₁_C1, hsum₁⟩ := exists_mem_support_windowSum_eq lo₁ hi₁ C₁
  obtain ⟨d₂, hd₂_C2, hsum₂⟩ := exists_mem_support_windowSum_eq lo₂ hi₂ C₂
  have hd₁_poly : exponentToReal d₁ ∈ newtonPolytope (postnikovStanleyPoly u w) :=
    subset_convexHull ℝ _ ⟨d₁, Finset.mem_coe.mpr (chainWeight_support_subset_poly C₁ hd₁_C1), rfl⟩
  have hd₂_poly : exponentToReal d₂ ∈ newtonPolytope (postnikovStanleyPoly u w) :=
    subset_convexHull ℝ _ ⟨d₂, Finset.mem_coe.mpr (chainWeight_support_subset_poly C₂ hd₂_C2), rfl⟩
  rw [← hnewton] at hd₁_poly hd₂_poly
  have hle₁_real := windowCount_le_real_sum_of_mem_newtonPolytope lo₁ hi₁ C hd₁_poly
  have hle₂_real := windowCount_le_real_sum_of_mem_newtonPolytope lo₂ hi₂ C hd₂_poly
  have hle₁ : windowCount lo₁ hi₁ C ≤ windowCount lo₁ hi₁ C₁ := by
    have hcast : (∑ c ∈ Finset.univ.filter (fun c : Fin (n - 1) => lo₁ ≤ c.1 ∧ c.1 < hi₁),
        exponentToReal d₁ c) = (windowSum lo₁ hi₁ d₁ : ℝ) := by
      simp [windowSum, exponentToReal]
    rw [hcast, hsum₁] at hle₁_real
    exact_mod_cast hle₁_real
  have hle₂ : windowCount lo₂ hi₂ C ≤ windowCount lo₂ hi₂ C₂ := by
    have hcast : (∑ c ∈ Finset.univ.filter (fun c : Fin (n - 1) => lo₂ ≤ c.1 ∧ c.1 < hi₂),
        exponentToReal d₂ c) = (windowSum lo₂ hi₂ d₂ : ℝ) := by
      simp [windowSum, exponentToReal]
    rw [hcast, hsum₂] at hle₂_real
    exact_mod_cast hle₂_real
  have hstrict := hbound C
  omega

end TwoWindowObstruction

section LeftReversalSymmetry

/-- Transport a saturated chain along endpoint equalities. -/
def SaturatedChain.cast {n : ℕ} {u₁ w₁ u₂ w₂ : Equiv.Perm (Fin n)}
    (hu : u₁ = u₂) (hw : w₁ = w₂) (C : SaturatedChain u₁ w₁) : SaturatedChain u₂ w₂ :=
  hu ▸ hw ▸ C

@[simp] lemma SaturatedChain.steps_cast {n : ℕ} {u₁ w₁ u₂ w₂ : Equiv.Perm (Fin n)}
    (hu : u₁ = u₂) (hw : w₁ = w₂) (C : SaturatedChain u₁ w₁) :
    (C.cast hu hw).steps = C.steps := by
  subst hu; subst hw; rfl

/-- Equivalence of saturated chains under left-multiplication by `w₀`. -/
def SaturatedChain.revLeftEquiv {n : ℕ} (u w : Equiv.Perm (Fin n)) :
    SaturatedChain u w ≃ SaturatedChain (PostnikovStanley.revLeft w) (PostnikovStanley.revLeft u) where
  toFun := SaturatedChain.revLeft
  invFun C := C.revLeft.cast (revLeft_revLeft u) (revLeft_revLeft w)
  left_inv C := by
    apply SaturatedChain.steps_injective
    simp [SaturatedChain.steps_revLeft]
  right_inv C := by
    apply SaturatedChain.steps_injective
    simp [SaturatedChain.steps_revLeft]

lemma chainWeight_revLeft {n : ℕ} {u w : Equiv.Perm (Fin n)} (C : SaturatedChain u w) :
    chainWeight C.revLeft = chainWeight C := by
  rw [chainWeight_eq_list_prod, chainWeight_eq_list_prod, SaturatedChain.steps_revLeft,
    List.map_reverse, List.prod_reverse]

/-- Left-multiplication by `w₀` preserves the Postnikov–Stanley polynomial verbatim:
`D_{w₀ w}^{w₀ u} = D_u^w`. -/
theorem postnikovStanleyPoly_revLeft {n : ℕ} (u w : Equiv.Perm (Fin n)) :
    postnikovStanleyPoly (revLeft w) (revLeft u) = postnikovStanleyPoly u w := by
  by_cases hle : BruhatLe u w
  · obtain ⟨C₀⟩ := hle
    have hlen : invCount (revLeft u) - invCount (revLeft w) = invCount w - invCount u := by
      rw [← C₀.revLeft.length_eq_invCount_sub, ← C₀.length_eq_invCount_sub,
        ← C₀.revLeft.length_steps, ← C₀.length_steps, SaturatedChain.steps_revLeft,
        List.length_reverse]
    rw [postnikovStanleyPoly, postnikovStanleyPoly, hlen]
    congr 1
    refine Fintype.sum_equiv (SaturatedChain.revLeftEquiv u w).symm
      (fun C => chainWeight C) (fun C => chainWeight C) fun C => ?_
    have hEq := (SaturatedChain.revLeftEquiv u w).apply_symm_apply C
    have hw : chainWeight ((SaturatedChain.revLeftEquiv u w)
        ((SaturatedChain.revLeftEquiv u w).symm C)) = chainWeight C := by
      rw [hEq]
    simpa [SaturatedChain.revLeftEquiv, chainWeight_revLeft] using hw.symm
  · have hle' : ¬ BruhatLe (revLeft w) (revLeft u) := fun h => hle (bruhatLe_revLeft_iff.mp h)
    have : IsEmpty (SaturatedChain u w) := ⟨fun C => hle ⟨C⟩⟩
    have : IsEmpty (SaturatedChain (revLeft w) (revLeft u)) := ⟨fun C => hle' ⟨C⟩⟩
    simp [postnikovStanleyPoly]

/-- **Left-Reversal Symmetry of SCNP** (Shah, `arXiv:2611.37903v1`, Lemma 2.3):
`[w₀ w, w₀ u]` has SCNP if and only if `[u, w]` has SCNP. -/
theorem hasSCNP_revLeft_iff {n : ℕ} {u w : Equiv.Perm (Fin n)} :
    HasSCNP (revLeft w) (revLeft u) ↔ HasSCNP u w := by
  constructor <;> rintro ⟨C, hnewton⟩
  · refine ⟨(SaturatedChain.revLeftEquiv u w).symm C, ?_⟩
    have hEq := (SaturatedChain.revLeftEquiv u w).apply_symm_apply C
    have hw : chainWeight ((SaturatedChain.revLeftEquiv u w).symm C) = chainWeight C := by
      have h1 : chainWeight ((SaturatedChain.revLeftEquiv u w)
          ((SaturatedChain.revLeftEquiv u w).symm C)) = chainWeight C := by
        rw [hEq]
      simpa [SaturatedChain.revLeftEquiv, chainWeight_revLeft] using h1
    rw [hw, ← postnikovStanleyPoly_revLeft]
    exact hnewton
  · refine ⟨C.revLeft, ?_⟩
    rw [chainWeight_revLeft, postnikovStanleyPoly_revLeft]
    exact hnewton

/-- Left-reversal symmetry for the support-equality formulation `HasSupportSCNP`
(Shah, `arXiv:2611.37903v1`, Lemma 2.3). -/
theorem hasSupportSCNP_revLeft_iff {n : ℕ} {u w : Equiv.Perm (Fin n)} :
    HasSupportSCNP (revLeft w) (revLeft u) ↔ HasSupportSCNP u w := by
  constructor <;> rintro ⟨C, hsupp⟩
  · refine ⟨(SaturatedChain.revLeftEquiv u w).symm C, ?_⟩
    have hEq := (SaturatedChain.revLeftEquiv u w).apply_symm_apply C
    have hw : chainWeight ((SaturatedChain.revLeftEquiv u w).symm C) = chainWeight C := by
      have h1 : chainWeight ((SaturatedChain.revLeftEquiv u w)
          ((SaturatedChain.revLeftEquiv u w).symm C)) = chainWeight C := by
        rw [hEq]
      simpa [SaturatedChain.revLeftEquiv, chainWeight_revLeft] using h1
    rw [hw, ← postnikovStanleyPoly_revLeft]
    exact hsupp
  · refine ⟨C.revLeft, ?_⟩
    rw [chainWeight_revLeft, postnikovStanleyPoly_revLeft]
    exact hsupp

end LeftReversalSymmetry

end PostnikovStanley

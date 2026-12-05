module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shucheng Kang, Haoyu Han, Antoine Groudiev, and Heng Yang, "Factorization-free Orthogonal
Projection onto the Positive Semidefinite Cone with Composite Polynomial Filtering",
arXiv:2507.09165 (2025), https://arxiv.org/abs/2507.09165. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Algebra.Polynomial.Parity
public import PaperLib.NumericalAnalysis.Approximation.Lagrange
public import Papers.arxiv_2507_09165.MatrixNorms

/-!
# Odd Polynomials, Haar Uniqueness, de la Vallée Poussin, and Sign Reduction

Odd polynomial approximation foundations on compact positive intervals `Set.Icc a b` (`0 < a < b`)
for `arXiv:2507.09165`:
1. **Odd polynomials (`ℝ_d^odd[x]`)**: submodule `oddDegreeLE d` on canonical `Polynomial.IsOdd`,
   linear equivalence `oddDegreeLEEquivDegreeLT` with `Polynomial.degreeLT ℝ ((d + 1) / 2)`, finite
   dimensionality, and Haar root uniqueness `eq_zero_of_oddDegreeLE_of_eval_pos_eq_zero` on
   `(0, ∞)`.
2. **Best odd approximation and de la Vallée Poussin bound**: `bestOddError`, existence
   `exists_bestOddApproximant`, `IsOddEquioscillatingOn`, and the odd de la Vallée Poussin lower
   bound `le_bestOddError_of_alternating`.
3. **Odd-sign reduction on `[-b, -a] ∪ [a, b]`**: equivalence of uniform `signPaper` error on
   `[-b, -a] ∪ [a, b]` and uniform error against `1` on `[a, b]`
   (`forall_eval_sub_signPaper_abs_le_iff` and `sSup_eval_sub_signPaper_eq_norm`).

## Main declarations

`Papers.arxiv_2507_09165.oddDegreeLE`, `Papers.arxiv_2507_09165.oddMulXCompSq`,
`Papers.arxiv_2507_09165.oddDegreeLEEquivDegreeLT`,
`Papers.arxiv_2507_09165.finrank_oddDegreeLE`,
`Papers.arxiv_2507_09165.eq_zero_of_oddDegreeLE_of_eval_pos_eq_zero`,
`Papers.arxiv_2507_09165.bestOddError`,
`Papers.arxiv_2507_09165.exists_bestOddApproximant`,
`Papers.arxiv_2507_09165.IsOddEquioscillatingOn`,
`Papers.arxiv_2507_09165.le_bestOddError_of_alternating`,
`Papers.arxiv_2507_09165.le_bestOddError_of_forall_le_alternating`,
`Papers.arxiv_2507_09165.forall_eval_sub_signPaper_abs_le_iff`,
`Papers.arxiv_2507_09165.sSup_eval_sub_signPaper_eq_norm`.

## Source correspondence

Compiled TeX in `arXiv:2507.09165`:
- `sections/method_new.tex`: odd-polynomial space `\mathbb{R}^{\mathrm{odd}}_d[x]` in
  `\label{eq:comp:minimax-sign}` and odd-symmetry reduction `\label{eq:comp:remez-1}`.
- `sections/appendix.tex`: odd-polynomial Haar basis and minimax problem `\label{app:eq:minimax}`.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2507_09165

/-! ### 1. Odd Polynomials, Odd–Quadratic Equivalence, and Haar Uniqueness -/

section OddPolynomials

/-- Subspace `ℝ_d^odd[x]` of odd real univariate polynomials of degree at most `d`. -/
noncomputable def oddDegreeLE (d : ℕ) : Submodule ℝ ℝ[X] where
  carrier := {p : ℝ[X] | p ∈ Polynomial.degreeLE ℝ d ∧ p.IsOdd}
  zero_mem' := ⟨zero_mem _, Polynomial.IsOdd.zero⟩
  add_mem' hp hq := ⟨add_mem hp.1 hq.1, hp.2.add hq.2⟩
  smul_mem' c _ hp := ⟨Submodule.smul_mem _ c hp.1, hp.2.smul c⟩

/-- Definitional unfolding of `oddDegreeLE`. -/
theorem oddDegreeLE_def (d : ℕ) :
    (oddDegreeLE d : Set ℝ[X]) = {p : ℝ[X] | p ∈ Polynomial.degreeLE ℝ d ∧ p.IsOdd} := by rfl

/-- Membership characterization for `oddDegreeLE`. -/
@[simp, grind =]
theorem mem_oddDegreeLE {d : ℕ} {p : ℝ[X]} :
    p ∈ oddDegreeLE d ↔ p ∈ Polynomial.degreeLE ℝ d ∧ p.IsOdd := by exact .rfl

/-- Monotonicity of `oddDegreeLE` in the degree bound. -/
theorem oddDegreeLE_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : oddDegreeLE d₁ ≤ oddDegreeLE d₂ :=
  fun _ hp ↦ ⟨Polynomial.degreeLE_mono (Nat.cast_le.mpr h) (mem_oddDegreeLE.mp hp).1,
    (mem_oddDegreeLE.mp hp).2⟩

/-- The degree-`0` odd polynomial subspace is trivial (`⊥`). -/
@[simp] theorem oddDegreeLE_zero : oddDegreeLE 0 = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  rw [Submodule.mem_bot]
  have hdeg : p.degree ≤ 0 := Polynomial.mem_degreeLE.mp (mem_oddDegreeLE.mp hp).1
  have hC := Polynomial.eq_C_of_degree_le_zero hdeg
  rw [hC, (mem_oddDegreeLE.mp hp).2.coeff_zero_eq_zero, map_zero]

/-- Oddification map `q ↦ X * q(X^2)` converting any polynomial `q` into an odd polynomial. -/
noncomputable def oddMulXCompSq (q : ℝ[X]) : ℝ[X] :=
  Polynomial.X * q.comp (Polynomial.X ^ 2)

/-- Definitional unfolding of `oddMulXCompSq`. -/
theorem oddMulXCompSq_def (q : ℝ[X]) :
    oddMulXCompSq q = Polynomial.X * q.comp (Polynomial.X ^ 2) := by rfl

/-- Pointwise evaluation of `oddMulXCompSq`. -/
@[simp, grind =]
theorem eval_oddMulXCompSq (q : ℝ[X]) (x : ℝ) :
    (oddMulXCompSq q).eval x = x * q.eval (x ^ 2) := by
  simp [oddMulXCompSq_def]

private lemma oddMulXCompSq_monomial (m : ℕ) (a : ℝ) :
    oddMulXCompSq (Polynomial.monomial m a) = Polynomial.C a * Polynomial.X ^ (2 * m + 1) := by
  rw [oddMulXCompSq_def, Polynomial.monomial_comp, mul_left_comm, ← pow_mul, ← pow_succ']

/-- Even-degree coefficients of `oddMulXCompSq q` vanish. -/
@[simp] theorem coeff_oddMulXCompSq_two_mul (q : ℝ[X]) (r : ℕ) :
    (oddMulXCompSq q).coeff (2 * r) = 0 := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    simp only [oddMulXCompSq_def, Polynomial.add_comp, mul_add, Polynomial.coeff_add] at h₁ h₂ ⊢
    rw [h₁, h₂, add_zero]
  | monomial m a =>
    rw [oddMulXCompSq_monomial, Polynomial.coeff_C_mul_X_pow, ite_eq_right]
    intro h
    omega

/-- Odd-degree coefficients of `oddMulXCompSq q` recover the coefficients of `q`. -/
@[simp] theorem coeff_oddMulXCompSq_two_mul_add_one (q : ℝ[X]) (r : ℕ) :
    (oddMulXCompSq q).coeff (2 * r + 1) = q.coeff r := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    simp only [oddMulXCompSq_def, Polynomial.add_comp, mul_add, Polynomial.coeff_add] at h₁ h₂ ⊢
    rw [h₁, h₂]
  | monomial m a =>
    rw [oddMulXCompSq_monomial, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    by_cases h : m = r
    · subst h; simp
    · rw [ite_eq_right (by omega), Finsupp.single_apply, ite_eq_right (by omega)]

/-- Every polynomial of the form `oddMulXCompSq q` is odd (`Polynomial.IsOdd`). -/
theorem isOdd_oddMulXCompSq (q : ℝ[X]) : (oddMulXCompSq q).IsOdd := by
  rw [Polynomial.isOdd_iff]
  rintro k ⟨r, rfl⟩
  rw [← two_mul]
  exact coeff_oddMulXCompSq_two_mul q r

/-- `oddMulXCompSq` is injective. -/
theorem oddMulXCompSq_injective : Function.Injective oddMulXCompSq := by
  intro q₁ q₂ h
  ext r
  rw [← coeff_oddMulXCompSq_two_mul_add_one q₁ r, h, coeff_oddMulXCompSq_two_mul_add_one]

/-- Degree characterization for `oddMulXCompSq`:
`oddMulXCompSq q ∈ oddDegreeLE d` if and only if `q ∈ Polynomial.degreeLT ℝ ((d + 1) / 2)`. -/
theorem oddMulXCompSq_mem_oddDegreeLE_iff {d : ℕ} {q : ℝ[X]} :
    oddMulXCompSq q ∈ oddDegreeLE d ↔ q ∈ Polynomial.degreeLT ℝ ((d + 1) / 2) := by
  rw [mem_oddDegreeLE, Polynomial.mem_degreeLE, Polynomial.mem_degreeLT,
    Polynomial.degree_le_iff_coeff_zero, Polynomial.degree_lt_iff_coeff_zero]
  refine ⟨fun h r hr ↦ ?_, fun h ↦ ⟨fun k hk ↦ ?_, isOdd_oddMulXCompSq q⟩⟩
  · rw [← coeff_oddMulXCompSq_two_mul_add_one q r]
    exact h.1 (2 * r + 1) (by exact_mod_cast (by omega : d < 2 * r + 1))
  · rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [← two_mul]; exact coeff_oddMulXCompSq_two_mul q r
    · rw [coeff_oddMulXCompSq_two_mul_add_one]
      have hk_nat : d < 2 * r + 1 := by exact_mod_cast hk
      exact h r (by omega)

/-- Linear equivalence between `Polynomial.degreeLT ℝ ((d + 1) / 2)` and
`oddDegreeLE d` via `q ↦ X * q(X^2)`. -/
noncomputable def oddDegreeLEEquivDegreeLT (d : ℕ) :
    Polynomial.degreeLT ℝ ((d + 1) / 2) ≃ₗ[ℝ] oddDegreeLE d where
  toFun q := ⟨oddMulXCompSq q.1, oddMulXCompSq_mem_oddDegreeLE_iff.mpr q.2⟩
  map_add' q₁ q₂ := Subtype.ext <| by
    simp [oddMulXCompSq_def, Polynomial.add_comp, mul_add]
  map_smul' c q := Subtype.ext <| by
    simp [oddMulXCompSq_def, Polynomial.smul_eq_C_mul, Polynomial.mul_comp, mul_left_comm]
  invFun p :=
    ⟨∑ r ∈ Finset.range ((d + 1) / 2), Polynomial.C (p.1.coeff (2 * r + 1)) * Polynomial.X ^ r,
      by
        rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
        intro k hk
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        exact Finset.sum_eq_zero fun r hr ↦ by
          have hr_lt : r < (d + 1) / 2 := Finset.mem_range.mp hr
          rw [ite_eq_right]
          intro hkr
          omega⟩
  left_inv q := Subtype.ext <| by
    ext r
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      coeff_oddMulXCompSq_two_mul_add_one]
    by_cases hr : r < (d + 1) / 2
    · rw [Finset.sum_eq_single r
        (fun i _ hi ↦ by rw [ite_eq_right]; exact fun h ↦ absurd h.symm hi)
        (fun hmem ↦ absurd (Finset.mem_range.mpr hr) hmem)]
      simp
    · rw [Finset.sum_eq_zero fun i hi ↦ by
        rw [ite_eq_right]; intro h; have := Finset.mem_range.mp hi; omega]
      exact ((Polynomial.degree_lt_iff_coeff_zero q.1 ((d + 1) / 2)).mp
        (Polynomial.mem_degreeLT.mp q.2) r (Nat.le_of_not_lt hr)).symm
  right_inv p := Subtype.ext <| by
    ext k
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [← two_mul, coeff_oddMulXCompSq_two_mul,
        Polynomial.isOdd_iff.mp (mem_oddDegreeLE.mp p.2).2 (2 * r) ⟨r, two_mul r⟩]
    · rw [coeff_oddMulXCompSq_two_mul_add_one, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      by_cases hr : r < (d + 1) / 2
      · rw [Finset.sum_eq_single r
          (fun i _ hi ↦ by rw [ite_eq_right]; exact fun h ↦ absurd h.symm hi)
          (fun hmem ↦ absurd (Finset.mem_range.mpr hr) hmem)]
        simp
      · rw [Finset.sum_eq_zero fun i hi ↦ by
          rw [ite_eq_right]; intro h; have := Finset.mem_range.mp hi; omega]
        exact ((Polynomial.degree_le_iff_coeff_zero p.1 (d : WithBot ℕ)).mp
          (Polynomial.mem_degreeLE.mp (mem_oddDegreeLE.mp p.2).1)
          (2 * r + 1) (by exact_mod_cast (by omega : d < 2 * r + 1))).symm

/-- Pointwise action of `oddDegreeLEEquivDegreeLT`. -/
@[simp, grind =]
theorem oddDegreeLEEquivDegreeLT_apply (d : ℕ) (q : Polynomial.degreeLT ℝ ((d + 1) / 2)) :
    (oddDegreeLEEquivDegreeLT d q).1 = oddMulXCompSq q.1 := by rfl

/-- Coefficient evaluation of the inverse `oddDegreeLEEquivDegreeLT.symm`. -/
@[simp, grind =]
theorem oddDegreeLEEquivDegreeLT_symm_coeff (d : ℕ) (p : oddDegreeLE d) (r : ℕ) :
    ((oddDegreeLEEquivDegreeLT d).symm p).1.coeff r = p.1.coeff (2 * r + 1) := by
  have h := congrArg (fun x : oddDegreeLE d ↦ x.1.coeff (2 * r + 1))
    ((oddDegreeLEEquivDegreeLT d).apply_symm_apply p)
  simpa only [oddDegreeLEEquivDegreeLT_apply, coeff_oddMulXCompSq_two_mul_add_one] using h

/-- `oddDegreeLE d` is finite-dimensional over `ℝ`. -/
instance instFiniteOddDegreeLE (d : ℕ) : Module.Finite ℝ (oddDegreeLE d) :=
  Module.Finite.equiv
    ((Polynomial.degreeLTEquiv ℝ ((d + 1) / 2)).symm.trans (oddDegreeLEEquivDegreeLT d))

/-- The dimension of `oddDegreeLE d` over `ℝ` is `(d + 1) / 2`. -/
theorem finrank_oddDegreeLE (d : ℕ) : Module.finrank ℝ (oddDegreeLE d) = (d + 1) / 2 := by
  rw [← (oddDegreeLEEquivDegreeLT d).finrank_eq,
    (Polynomial.degreeLTEquiv ℝ ((d + 1) / 2)).finrank_eq, Module.finrank_fin_fun]

/-- **Odd Haar uniqueness on `(0, ∞)`**: any polynomial `p ∈ oddDegreeLE d` vanishing at
`(d + 1) / 2` strictly positive distinct points is identically zero. -/
theorem eq_zero_of_oddDegreeLE_of_eval_pos_eq_zero {d : ℕ} {p : ℝ[X]}
    (hp : p ∈ oddDegreeLE d) {z : Fin ((d + 1) / 2) → ℝ} (hz_pos : ∀ j, 0 < z j)
    (hz_inj : Function.Injective z) (hz_eval : ∀ j, p.eval (z j) = 0) :
    p = 0 := by
  let q : Polynomial.degreeLT ℝ ((d + 1) / 2) := (oddDegreeLEEquivDegreeLT d).symm ⟨p, hp⟩
  have hpq : p = oddMulXCompSq q.1 := by
    have h := congrArg Subtype.val ((oddDegreeLEEquivDegreeLT d).apply_symm_apply ⟨p, hp⟩)
    simpa only [oddDegreeLEEquivDegreeLT_apply] using h.symm
  have hq_eval : ∀ j : Fin ((d + 1) / 2), q.1.eval (z j ^ 2) = 0 := fun j ↦ by
    have hj := hz_eval j
    rw [hpq, eval_oddMulXCompSq] at hj
    exact (mul_eq_zero.mp hj).resolve_left (hz_pos j).ne'
  have hsq_inj : Function.Injective (fun j : Fin ((d + 1) / 2) ↦ z j ^ 2) := by
    intro i j hij
    apply hz_inj
    rcases lt_trichotomy (z i) (z j) with hlt | heq | hgt
    · exact absurd hij ((sq_lt_sq₀ (hz_pos i).le (hz_pos j).le).mpr hlt).ne
    · exact heq
    · exact absurd hij.symm ((sq_lt_sq₀ (hz_pos j).le (hz_pos i).le).mpr hgt).ne
  have hdeg_lt : q.1.degree < (Finset.univ : Finset (Fin ((d + 1) / 2))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Polynomial.mem_degreeLT.mp q.2
  have hq0 : q.1 = 0 :=
    Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hsq_inj.injOn hdeg_lt
      (fun j _ ↦ hq_eval j)
  rw [hpq, hq0, oddMulXCompSq_def, Polynomial.zero_comp, mul_zero]

end OddPolynomials

/-! ### 2. Best Odd Uniform Error, Existence, and de la Vallée Poussin Bound -/

section BestOddApproximation

/-- Best uniform approximation error of `g : C(Set.Icc a b, ℝ)` over `oddDegreeLE d`. -/
noncomputable def bestOddError (a b : ℝ) (d : ℕ) (g : C(Set.Icc a b, ℝ)) : ℝ :=
  sInf (Set.range fun p : oddDegreeLE d ↦ ‖g - p.1.toContinuousMapOn (Set.Icc a b)‖)

/-- Definitional unfolding of `bestOddError`. -/
theorem bestOddError_def (a b : ℝ) (d : ℕ) (g : C(Set.Icc a b, ℝ)) :
    bestOddError a b d g =
      sInf (Set.range fun p : oddDegreeLE d ↦ ‖g - p.1.toContinuousMapOn (Set.Icc a b)‖) := by rfl

/-- `bestOddError` is nonnegative. -/
theorem bestOddError_nonneg (a b : ℝ) (d : ℕ) (g : C(Set.Icc a b, ℝ)) :
    0 ≤ bestOddError a b d g := by
  rw [bestOddError_def]
  exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨p, rfl⟩; exact norm_nonneg _)

/-- Every odd polynomial `p ∈ oddDegreeLE d` bounds `bestOddError a b d g` from above. -/
theorem bestOddError_le_of_mem_oddDegreeLE {a b : ℝ} {d : ℕ} (g : C(Set.Icc a b, ℝ))
    {p : ℝ[X]} (hp : p ∈ oddDegreeLE d) :
    bestOddError a b d g ≤ ‖g - p.toContinuousMapOn (Set.Icc a b)‖ := by
  rw [bestOddError_def]
  exact csInf_le ⟨0, by rintro _ ⟨q, rfl⟩; exact norm_nonneg _⟩ ⟨⟨p, hp⟩, rfl⟩

/-- Increasing the degree bound `d₁ ≤ d₂` does not increase `bestOddError`. -/
theorem bestOddError_anti (a b : ℝ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (g : C(Set.Icc a b, ℝ)) :
    bestOddError a b d₂ g ≤ bestOddError a b d₁ g := by
  rw [bestOddError_def]
  exact le_csInf (Set.range_nonempty _) (by
    rintro _ ⟨p, rfl⟩
    exact bestOddError_le_of_mem_oddDegreeLE g (oddDegreeLE_mono hd p.2))

/-- **Existence of a best odd polynomial approximant** in `oddDegreeLE d`. -/
theorem exists_bestOddApproximant (a b : ℝ) (d : ℕ) (g : C(Set.Icc a b, ℝ)) :
    ∃ p ∈ oddDegreeLE d, ‖g - p.toContinuousMapOn (Set.Icc a b)‖ = bestOddError a b d g := by
  let φ : ℝ[X] →ₗ[ℝ] C(Set.Icc a b, ℝ) :=
    (Polynomial.toContinuousMapOnAlgHom (Set.Icc a b)).toLinearMap
  let V : Submodule ℝ C(Set.Icc a b, ℝ) := (oddDegreeLE d).map φ
  have hfin : Module.Finite ℝ V := Module.Finite.map (oddDegreeLE d) φ
  let K : Set V := Metric.closedBall 0 (2 * ‖g‖)
  have hK_compact : IsCompact K := isCompact_closedBall 0 (2 * ‖g‖)
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  have hcont : ContinuousOn (fun v : V ↦ ‖g - v.1‖) K := by fun_prop
  obtain ⟨v₀, -, hv₀_min⟩ := hK_compact.exists_isMinOn hK_ne hcont
  have hv₀_all : ∀ v : V, ‖g - v₀.1‖ ≤ ‖g - v.1‖ := fun v ↦ by
    by_cases hv : v ∈ K
    · exact hv₀_min hv
    · have hv_gt : 2 * ‖g‖ < ‖v.1‖ := by
        simpa [K, Metric.mem_closedBall, dist_zero_right] using hv
      have h0K : (0 : V) ∈ K := Metric.mem_closedBall_self (by positivity)
      have hv₀_le : ‖g - v₀.1‖ ≤ ‖g‖ := by simpa using hv₀_min h0K
      have htri : ‖v.1‖ - ‖g‖ ≤ ‖g - v.1‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le v.1 g
      linarith
  obtain ⟨p, hp, hpv⟩ := Submodule.mem_map.mp v₀.2
  refine ⟨p, hp, le_antisymm ?_ (bestOddError_le_of_mem_oddDegreeLE g hp)⟩
  rw [bestOddError_def]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨q, rfl⟩
  have hle := hv₀_all ⟨φ q.1, Submodule.mem_map_of_mem q.2⟩
  simpa [φ, ← hpv] using hle

/-- Odd alternating equioscillation of `g - p` on `Set.Icc a b` at `(d + 1) / 2 + 1` strictly
increasing nodes. -/
def IsOddEquioscillatingOn (a b : ℝ) (d : ℕ) (g : C(Set.Icc a b, ℝ)) (p : ℝ[X]) : Prop :=
  p ∈ oddDegreeLE d ∧
    ∃ (x : Fin ((d + 1) / 2 + 1) → ℝ) (hx : ∀ k, x k ∈ Set.Icc a b) (σ : ℝ),
      StrictMono x ∧ (σ = 1 ∨ σ = -1) ∧
        ∀ k : Fin ((d + 1) / 2 + 1),
          g ⟨x k, hx k⟩ - p.eval (x k) =
            σ * (-1) ^ (k : ℕ) * ‖g - p.toContinuousMapOn (Set.Icc a b)‖

/-- Definitional unfolding of `IsOddEquioscillatingOn`. -/
theorem isOddEquioscillatingOn_def (a b : ℝ) (d : ℕ) (g : C(Set.Icc a b, ℝ)) (p : ℝ[X]) :
    IsOddEquioscillatingOn a b d g p = (p ∈ oddDegreeLE d ∧
      ∃ (x : Fin ((d + 1) / 2 + 1) → ℝ) (hx : ∀ k, x k ∈ Set.Icc a b) (σ : ℝ),
        StrictMono x ∧ (σ = 1 ∨ σ = -1) ∧
          ∀ k : Fin ((d + 1) / 2 + 1),
            g ⟨x k, hx k⟩ - p.eval (x k) =
              σ * (-1) ^ (k : ℕ) * ‖g - p.toContinuousMapOn (Set.Icc a b)‖) := by rfl

/-- Characterization of `IsOddEquioscillatingOn`. -/
@[simp, grind =]
theorem isOddEquioscillatingOn_iff {a b : ℝ} {d : ℕ} {g : C(Set.Icc a b, ℝ)} {p : ℝ[X]} :
    IsOddEquioscillatingOn a b d g p ↔
      p ∈ oddDegreeLE d ∧
        ∃ (x : Fin ((d + 1) / 2 + 1) → ℝ) (hx : ∀ k, x k ∈ Set.Icc a b) (σ : ℝ),
          StrictMono x ∧ (σ = 1 ∨ σ = -1) ∧
            ∀ k : Fin ((d + 1) / 2 + 1),
              g ⟨x k, hx k⟩ - p.eval (x k) =
                σ * (-1) ^ (k : ℕ) * ‖g - p.toContinuousMapOn (Set.Icc a b)‖ := by exact .rfl

private lemma abs_sign_mul_negOnePow {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    |σ * (-1) ^ k| = 1 := by
  rcases hσ with rfl | rfl <;> simp

private lemma sign_mul_negOnePow_sq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    (σ * (-1) ^ k) ^ 2 = 1 := by
  rw [← sq_abs, abs_sign_mul_negOnePow hσ k, one_pow]

private lemma sign_negOnePow_mul_eq_abs {σ y : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ)
    (hpos : 0 < σ * (-1) ^ k * y) : σ * (-1) ^ k * y = |y| := by
  rw [← abs_of_pos hpos, abs_mul, abs_sign_mul_negOnePow hσ k, one_mul]

private lemma signed_res_le_norm {a b σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ)
    (f : C(Set.Icc a b, ℝ)) (q : ℝ[X]) (x : ℝ) (hx : x ∈ Set.Icc a b) :
    σ * (-1) ^ k * (f ⟨x, hx⟩ - q.eval x) ≤ ‖f - q.toContinuousMapOn (Set.Icc a b)‖ :=
  (le_abs_self _).trans (by
    rw [abs_mul, abs_sign_mul_negOnePow hσ k, one_mul]
    simpa [Real.norm_eq_abs] using
      ContinuousMap.norm_coe_le_norm (f - q.toContinuousMapOn (Set.Icc a b)) ⟨x, hx⟩)

/-- **Odd de la Vallée Poussin lower bound**: if `0 < a` and `g - p` alternates strictly in sign
along `(d + 1) / 2 + 1` strictly increasing nodes in `Set.Icc a b` for `p ∈ oddDegreeLE d`, then
the minimum nodal residual magnitude bounds `bestOddError a b d g` from below. -/
theorem le_bestOddError_of_alternating {a b : ℝ} (ha : 0 < a) (g : C(Set.Icc a b, ℝ)) {d : ℕ}
    {p : ℝ[X]} (hp : p ∈ oddDegreeLE d) {x : Fin ((d + 1) / 2 + 1) → ℝ} (hx_mono : StrictMono x)
    (hx : ∀ k, x k ∈ Set.Icc a b) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (halt : ∀ k : Fin ((d + 1) / 2 + 1),
      0 < σ * (-1) ^ (k : ℕ) * (g ⟨x k, hx k⟩ - p.eval (x k))) :
    (Finset.univ.image fun k : Fin ((d + 1) / 2 + 1) ↦ |g ⟨x k, hx k⟩ - p.eval (x k)|).min'
        (Finset.univ_nonempty.image _) ≤
      bestOddError a b d g := by
  set S := Finset.univ.image fun k : Fin ((d + 1) / 2 + 1) ↦ |g ⟨x k, hx k⟩ - p.eval (x k)|
  set μ := S.min' (Finset.univ_nonempty.image _)
  obtain ⟨q, hq, hq_err⟩ := exists_bestOddApproximant a b d g
  by_contra! hlt
  rw [← hq_err] at hlt
  set r : ℝ[X] := q - p
  have hr_mem : r ∈ oddDegreeLE d := sub_mem hq hp
  have hr_sign : ∀ k : Fin ((d + 1) / 2 + 1), 0 < σ * (-1) ^ (k : ℕ) * r.eval (x k) := by
    intro k
    have hμ_le : μ ≤ |g ⟨x k, hx k⟩ - p.eval (x k)| :=
      Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    have hgp := sign_negOnePow_mul_eq_abs hσ k (halt k)
    have hgq := signed_res_le_norm hσ k g q (x k) (hx k)
    have hdecomp : σ * (-1) ^ (k : ℕ) * r.eval (x k) =
        σ * (-1) ^ (k : ℕ) * (g ⟨x k, hx k⟩ - p.eval (x k)) -
          σ * (-1) ^ (k : ℕ) * (g ⟨x k, hx k⟩ - q.eval (x k)) := by
      simp only [r, Polynomial.eval_sub]; ring
    linarith
  have hroots : ∀ j : Fin ((d + 1) / 2),
      ∃ z ∈ Set.Ioo (x j.castSucc) (x j.succ), r.eval z = 0 := by
    intro j
    have h0 := hr_sign j.castSucc
    have h1 := hr_sign j.succ
    rw [Fin.val_castSucc] at h0
    rw [Fin.val_succ, pow_succ] at h1
    have hmul : r.eval (x j.castSucc) * r.eval (x j.succ) < 0 := by
      have hprod := mul_pos h0 h1
      have hrew : (σ * (-1) ^ (j : ℕ) * r.eval (x j.castSucc)) *
          (σ * ((-1) ^ (j : ℕ) * -1) * r.eval (x j.succ)) =
          -((σ * (-1) ^ (j : ℕ)) ^ 2 * (r.eval (x j.castSucc) * r.eval (x j.succ))) := by ring
      rw [hrew, sign_mul_negOnePow_sq hσ j, one_mul] at hprod
      linarith
    have hle : x j.castSucc ≤ x j.succ := (hx_mono j.castSucc_lt_succ).le
    have hcont : ContinuousOn (fun t ↦ r.eval t) (Set.Icc (x j.castSucc) (x j.succ)) :=
      r.continuous.continuousOn
    have hne0 : r.eval (x j.castSucc) ≠ 0 := fun hz ↦
      lt_irrefl (0 : ℝ) (by rw [hz, zero_mul] at hmul; exact hmul)
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · exact intermediate_value_Ioo hle hcont ⟨hneg, pos_of_mul_neg_right hmul hneg.le⟩
    · exact intermediate_value_Ioo' hle hcont ⟨neg_of_mul_neg_right hmul hpos.le, hpos⟩
  choose z hz_mem hz_eval using hroots
  have hz_mono : StrictMono z := fun i j hij ↦
    ((hz_mem i).2.trans_le (hx_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij))).trans
      (hz_mem j).1
  have hz_pos : ∀ j, 0 < z j := fun j ↦ ha.trans_le ((hx j.castSucc).1.trans (hz_mem j).1.le)
  have hr0 : r = 0 :=
    eq_zero_of_oddDegreeLE_of_eval_pos_eq_zero hr_mem hz_pos hz_mono.injective hz_eval
  have h0 := hr_sign 0
  simp [hr0] at h0

/-- Threshold version of the odd de la Vallée Poussin lower bound. -/
theorem le_bestOddError_of_forall_le_alternating {a b : ℝ} (ha : 0 < a) (g : C(Set.Icc a b, ℝ))
    {d : ℕ} {p : ℝ[X]} (hp : p ∈ oddDegreeLE d) {x : Fin ((d + 1) / 2 + 1) → ℝ}
    (hx_mono : StrictMono x) (hx : ∀ k, x k ∈ Set.Icc a b) {σ μ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (halt : ∀ k : Fin ((d + 1) / 2 + 1),
      μ ≤ σ * (-1) ^ (k : ℕ) * (g ⟨x k, hx k⟩ - p.eval (x k))) :
    μ ≤ bestOddError a b d g := by
  by_cases hμ : μ ≤ 0
  · exact hμ.trans (bestOddError_nonneg a b d g)
  · push Not at hμ
    have halt_pos := fun k ↦ hμ.trans_le (halt k)
    refine le_trans ?_ (le_bestOddError_of_alternating ha g hp hx_mono hx hσ halt_pos)
    rw [Finset.le_min'_iff]
    rintro y hy
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    rw [← sign_negOnePow_mul_eq_abs hσ k (halt_pos k)]
    exact halt k

end BestOddApproximation

/-! ### 3. Odd-Sign Reduction on `[-b, -a] ∪ [a, b]` -/

section OddSignReduction

/-- **Odd-sign reduction on `[-b, -a] ∪ [a, b]`**: for `0 < a` and any odd polynomial `p`,
uniform approximation error against `signPaper` on `Set.Icc (-b) (-a) ∪ Set.Icc a b` reduces
to uniform approximation error against `1` on `Set.Icc a b`. -/
theorem forall_eval_sub_signPaper_abs_le_iff {a b : ℝ} (ha : 0 < a) {p : ℝ[X]} (hp : p.IsOdd)
    (M : ℝ) :
    (∀ x ∈ Set.Icc (-b) (-a) ∪ Set.Icc a b, |p.eval x - signPaper x| ≤ M) ↔
      ∀ x ∈ Set.Icc a b, |p.eval x - 1| ≤ M := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hx_pos : 0 < x := ha.trans_le hx.1
    simpa [signPaper_pos hx_pos] using h x (Or.inr hx)
  · rcases hx with hx_neg | hx_pos
    · have hnx : -x ∈ Set.Icc a b := ⟨by linarith [hx_neg.2], by linarith [hx_neg.1]⟩
      have hx_lt : x < 0 := by linarith [hx_neg.2]
      rw [signPaper_neg hx_lt, show p.eval x = -p.eval (-x) by linarith [hp.eval_neg x]]
      rw [show -p.eval (-x) - -1 = -(p.eval (-x) - 1) by ring, abs_neg]
      exact h (-x) hnx
    · rw [signPaper_pos (ha.trans_le hx_pos.1)]
      exact h x hx_pos

/-- Exact supremum equality for odd polynomials approximating `signPaper` on
`Set.Icc (-b) (-a) ∪ Set.Icc a b` (`0 < a ≤ b`). -/
theorem sSup_eval_sub_signPaper_eq_norm {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {p : ℝ[X]}
    (hp : p.IsOdd) :
    sSup ((fun x ↦ |p.eval x - signPaper x|) '' (Set.Icc (-b) (-a) ∪ Set.Icc a b)) =
      ‖(1 : C(Set.Icc a b, ℝ)) - p.toContinuousMapOn (Set.Icc a b)‖ := by
  set S : Set ℝ :=
    (fun x ↦ |p.eval x - signPaper x|) '' (Set.Icc (-b) (-a) ∪ Set.Icc a b)
  set E : ℝ := ‖(1 : C(Set.Icc a b, ℝ)) - p.toContinuousMapOn (Set.Icc a b)‖
  have hS_ne : S.Nonempty := ⟨|p.eval a - signPaper a|, a, Or.inr ⟨le_rfl, hab⟩, rfl⟩
  have hbd : BddAbove S := ⟨E, by
    rintro y ⟨x, hx, rfl⟩
    refine (forall_eval_sub_signPaper_abs_le_iff ha hp E).mpr (fun u hu ↦ ?_) x hx
    have hle := ContinuousMap.norm_coe_le_norm
      ((1 : C(Set.Icc a b, ℝ)) - p.toContinuousMapOn (Set.Icc a b)) ⟨u, hu⟩
    simpa [E, Real.norm_eq_abs, abs_sub_comm] using hle⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hS_ne ?_
    rintro y ⟨x, hx, rfl⟩
    refine (forall_eval_sub_signPaper_abs_le_iff ha hp E).mpr (fun t ht ↦ ?_) x hx
    have hle := ContinuousMap.norm_coe_le_norm
      ((1 : C(Set.Icc a b, ℝ)) - p.toContinuousMapOn (Set.Icc a b)) ⟨t, ht⟩
    simpa [E, Real.norm_eq_abs, abs_sub_comm] using hle
  · have hnonneg : 0 ≤ sSup S :=
      (abs_nonneg _).trans (le_csSup hbd ⟨a, Or.inr ⟨le_rfl, hab⟩, rfl⟩)
    refine (ContinuousMap.norm_le _ hnonneg).mpr fun t ↦ ?_
    have ht_mem : |p.eval t.1 - signPaper t.1| ∈ S := ⟨t.1, Or.inr t.2, rfl⟩
    simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply,
      Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply, Real.norm_eq_abs]
    rw [abs_sub_comm, ← signPaper_pos (ha.trans_le t.2.1)]
    exact le_csSup hbd ht_mem

end OddSignReduction

end Papers.arxiv_2507_09165

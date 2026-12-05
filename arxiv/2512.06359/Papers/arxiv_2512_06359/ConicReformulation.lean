module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Di Hou, Tianyun Tang, Kim-Chuan Toh, "A
   Low-rank Augmented Lagrangian Method for Polyhedral-SDP and Moment-SOS Relaxations of
   Polynomial Optimization", arXiv:2512.06359 (v1), https://arxiv.org/abs/2512.06359, DOI:
   https://doi.org/10.1007/s10107-026-02395-5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06359.Defs
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Convex.Extreme

/-!
# Convex Conic Reformulation, Polyhedral-SDP Relaxations, and Quadratic POP Example

This module formalizes Sections 1.2–1.3 (`\eqref{eq-POP-homo}`, `\eqref{eq-COP-nonconvex}`,
`\eqref{eq-SDP}`) and Appendix A of Di Hou, Tianyun Tang, and Kim-Chuan Toh, *A Low-rank
Augmented
Lagrangian Method for Polyhedral-SDP and Moment-SOS Relaxations of Polynomial Optimization*
(`arXiv:2512.06359v1`), inside `Papers.arxiv_2512_06359` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Homogenization and conic lifting**: `homogPopOptVal_eq_popOptVal`, `CoversHomogSupport`,
  `coversHomogSupport_univ`, `exists_symmFrobenius_rep_of_homogenizePoly`,
  `isCone_liftedConeSet`, `copOptVal_inter_eq_homogPopOptVal`, `copOptVal_inter_eq_popOptVal`.
- **Convex conic tightness and faces**: `thm_cop_equiv_conic`, `thm_cop_equiv`,
  `thm_cop_equiv_pop`, `convexHull_inter_eq_of_isExtreme`,
  `convexHull_inter_conicSliceSet_eq_of_isExtreme`.
- **Order-one SDP and CPP cones**: `homogExpOneEquiv`, `homogExpOneSymmEquiv`,
  `consistencySubspace_homogExp_one_eq_top`, `convexHull_liftedConeSet_univ_eq_psdCone`,
  `convexHull_liftedConeSet_nonnegOrthant_eq_cppCone`.
- **Polyhedral-SDP relaxations and Appendix A**: `polySdpOptVal_le_popOptVal`,
  `sdpOptVal_le_popOptVal`, `dnnOptVal_le_popOptVal`, `inner_exampleQ1_eq_zero_iff`,
  `exampleDnnOptVal_eq_fin4`, `exampleWitness_mem_popFeasibleSet`, `exampleDnnOptVal_bounds`.
-/

public section

namespace Papers.arxiv_2512_06359

open scoped Matrix

/-! ### Section 1.2: Homogenization and Nonconvex Conic Lifting -/

private theorem finsupp_sum_eq_sum_fin {m : ℕ} (α : Fin m →₀ ℕ) :
    (α.sum fun _ k ↦ k) = ∑ i : Fin m, α i :=
  Finsupp.sum_fintype _ _ fun _ ↦ rfl

/-- Prepending `1` embeds `(POP)` feasible points bijectively into homogenized feasible points. -/
theorem cons_one_mem_homogPopFeasibleSet_iff {n m : ℕ} (τ : ℕ) (D : Set (Fin n → ℝ))
    (f : Fin m → MvPolynomial (Fin n) ℝ) (w : Fin n → ℝ) :
    Fin.cons 1 w ∈ homogPopFeasibleSet τ D f ↔ w ∈ popFeasibleSet D f := by
  rw [mem_homogPopFeasibleSet_iff, cons_mem_liftedCone_iff, mem_popFeasibleSet_iff]
  simp [eval_cons_one_homogenizePoly]

/-- Optimal-value equivalence between `(POP)` and its degree-`2τ` homogenization. -/
theorem homogPopOptVal_eq_popOptVal {n m : ℕ} (τ : ℕ) (D : Set (Fin n → ℝ))
    (f₀ : MvPolynomial (Fin n) ℝ) (f : Fin m → MvPolynomial (Fin n) ℝ) :
    homogPopOptVal τ D f₀ f = popOptVal D f₀ f := by
  rw [homogPopOptVal_def, popOptVal_def, infObjVal_def, infObjVal_def]; congr 1; ext z
  refine ⟨fun ⟨x, hx, hz⟩ ↦ ?_, fun ⟨w, hw, hz⟩ ↦
    ⟨Fin.cons 1 w, (cons_one_mem_homogPopFeasibleSet_iff τ D f w).mpr hw,
      by dsimp only at hz ⊢; rwa [eval_cons_one_homogenizePoly]⟩⟩
  rw [mem_homogPopFeasibleSet_iff] at hx
  have hx_eq : x = Fin.cons 1 (fun i ↦ x i.succ) := by ext j; exact Fin.cases hx.2.1 (fun _ ↦ rfl) j
  refine ⟨fun i ↦ x i.succ, (cons_one_mem_homogPopFeasibleSet_iff τ D f _).mp ?_, ?_⟩
  · rw [← hx_eq]; exact mem_homogPopFeasibleSet_iff.mpr hx
  · dsimp only at hz ⊢; rwa [hx_eq, eval_cons_one_homogenizePoly] at hz

/-- Condition that `𝒜 × 𝒜` covers all monomial exponents appearing in `homogenizePoly (2 * τ) p`. -/
def CoversHomogSupport {n τ : ℕ} (𝒜 : Finset (HomogExp n τ)) (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ γ ∈ (homogenizePoly (2 * τ) p).support, ∃ α ∈ 𝒜, ∃ β ∈ 𝒜, α.1 + β.1 = γ

theorem coversHomogSupport_def {n τ : ℕ} (𝒜 : Finset (HomogExp n τ)) (p : MvPolynomial (Fin n) ℝ) :
    CoversHomogSupport 𝒜 p =
      (∀ γ ∈ (homogenizePoly (2 * τ) p).support, ∃ α ∈ 𝒜, ∃ β ∈ 𝒜, α.1 + β.1 = γ) := by
  dsimp [CoversHomogSupport]

@[simp] theorem coversHomogSupport_iff {n τ : ℕ} {𝒜 : Finset (HomogExp n τ)}
    {p : MvPolynomial (Fin n) ℝ} :
    CoversHomogSupport 𝒜 p ↔
      ∀ γ ∈ (homogenizePoly (2 * τ) p).support, ∃ α ∈ 𝒜, ∃ β ∈ 𝒜, α.1 + β.1 = γ := Iff.rfl

private theorem exists_finsupp_split {m : ℕ} :
    ∀ (τ₁ τ₂ : ℕ) (γ : Fin m →₀ ℕ), (γ.sum fun _ k ↦ k) = τ₁ + τ₂ →
      ∃ α β : Fin m →₀ ℕ, (α.sum fun _ k ↦ k) = τ₁ ∧ (β.sum fun _ k ↦ k) = τ₂ ∧ α + β = γ
  | 0, _, γ, hγ => ⟨0, γ, by simp, by omega, zero_add γ⟩
  | τ₁ + 1, τ₂, γ, hγ => by
      have ⟨j, hj⟩ : ∃ j : Fin m, γ j ≠ 0 := by
        by_contra! hall
        have hzero : (γ.sum fun _ k ↦ k) = 0 := by rw [finsupp_sum_eq_sum_fin]; simp [hall]
        omega
      let γ' : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (Function.update γ j (γ j - 1))
      have hγ_eq : γ' + Finsupp.single j 1 = γ := by
        ext k; by_cases hk : k = j
        · subst hk; simp [γ']; omega
        · simp [γ', hk]
      have hadd : (γ'.sum fun _ k ↦ k) + 1 = (γ.sum fun _ k ↦ k) := by
        rw [← hγ_eq, finsupp_sum_eq_sum_fin, finsupp_sum_eq_sum_fin]
        simp [Finsupp.add_apply, Finset.sum_add_distrib]
      obtain ⟨α', β', hα', hβ', hsplit⟩ := exists_finsupp_split τ₁ τ₂ γ' (by omega)
      refine ⟨α' + Finsupp.single j 1, β', ?_, hβ', by rw [add_right_comm, hsplit, hγ_eq]⟩
      rw [finsupp_sum_eq_sum_fin] at hα' ⊢; simp [Finsupp.add_apply, Finset.sum_add_distrib, hα']

/-- The full exponent set `Finset.univ` covers `homogenizePoly (2 * τ) p` when
`p.totalDegree ≤ 2 * τ`. -/
theorem coversHomogSupport_univ {n τ : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ 2 * τ) :
    CoversHomogSupport (Finset.univ : Finset (HomogExp n τ)) p := by
  rw [coversHomogSupport_iff]; intro γ hγ
  have hcoeff := MvPolynomial.mem_support_iff.mp hγ
  rw [homogenizePoly_def, MvPolynomial.coeff_sum] at hcoeff
  obtain ⟨δ, hδ, hδ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
  rw [MvPolynomial.coeff_monomial] at hδ_ne
  have hγ_eq : liftHomogExp (2 * τ) δ = γ := by
    by_contra hne; exact hδ_ne (ite_eq_right_iff.mpr fun h ↦ False.elim (hne h))
  have hdeg : (γ.sum fun _ k ↦ k) = τ + τ := by
    rw [← hγ_eq, sum_liftHomogExp (le_trans (MvPolynomial.le_totalDegree hδ) hp)]; omega
  obtain ⟨α₀, β₀, hα₀, hβ₀, hsum⟩ := exists_finsupp_split τ τ γ hdeg
  exact ⟨⟨α₀, hα₀⟩, Finset.mem_univ _, ⟨β₀, hβ₀⟩, Finset.mem_univ _, hsum⟩

private noncomputable def symmPairUnit {ι : Type*} (a b : ι) : Matrix.SymmFrobenius ι := by
  classical
  exact if a = b then Matrix.SymmFrobenius.symmSingle a a
    else (1 / 2 : ℝ) • Matrix.SymmFrobenius.symmSingle a b

private theorem inner_symmPairUnit {ι : Type*} [Fintype ι] (a b : ι) (X : Matrix.SymmFrobenius ι) :
    inner ℝ (symmPairUnit a b) X = X.toMatrix a b := by
  classical
  dsimp [symmPairUnit]; by_cases hab : a = b
  · subst hab; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hab h), real_inner_smul_left,
      Matrix.SymmFrobenius.inner_symmSingle_left_of_ne hab]; ring

/-- Every homogenized polynomial whose support is covered by `𝒜 × 𝒜` admits a symmetric matrix
representation against `liftedMonomialMatrix 𝒜 x`. -/
theorem exists_symmFrobenius_rep_of_homogenizePoly {n τ : ℕ} {𝒜 : Finset (HomogExp n τ)}
    {p : MvPolynomial (Fin n) ℝ} (hcov : CoversHomogSupport 𝒜 p) :
    ∃ Q : Matrix.SymmFrobenius 𝒜, ∀ x : Fin (n + 1) → ℝ,
      MvPolynomial.eval x (homogenizePoly (2 * τ) p) = inner ℝ Q (liftedMonomialMatrix 𝒜 x) := by
  rw [coversHomogSupport_iff] at hcov
  let q := homogenizePoly (2 * τ) p
  let pairOf : ∀ γ ∈ q.support, 𝒜 × 𝒜 := fun γ hγ ↦
    let h := hcov γ hγ
    (⟨h.choose, h.choose_spec.1⟩, ⟨h.choose_spec.2.choose, h.choose_spec.2.choose_spec.1⟩)
  refine ⟨∑ γ ∈ q.support.attach,
      q.coeff γ.1 • symmPairUnit (pairOf γ.1 γ.2).1 (pairOf γ.1 γ.2).2, fun x ↦ ?_⟩
  rw [MvPolynomial.eval_eq', ← Finset.sum_attach q.support, sum_inner]
  refine Finset.sum_congr rfl fun ⟨γ, hγ⟩ _ ↦ ?_
  rw [real_inner_smul_left, inner_symmPairUnit, toMatrix_liftedMonomialMatrix_apply,
    ← evalExp_add, (hcov γ hγ).choose_spec.2.choose_spec.2, evalExp_def]

/-- On `Finset.univ`, every polynomial of degree at most `2 * τ` admits a symmetric matrix
representation for its degree-`2τ` homogenization. -/
theorem exists_symmFrobenius_rep_of_totalDegree_le {n τ : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ 2 * τ) :
    ∃ Q : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ)), ∀ x : Fin (n + 1) → ℝ,
      MvPolynomial.eval x (homogenizePoly (2 * τ) p) =
        inner ℝ Q (liftedMonomialMatrix Finset.univ x) :=
  exists_symmFrobenius_rep_of_homogenizePoly (coversHomogSupport_univ hp)

/-- `liftedConeSet 𝒜 D` is nonempty if and only if `D` is nonempty. -/
@[simp] theorem liftedConeSet_nonempty_iff {n τ : ℕ} {𝒜 : Finset (HomogExp n τ)}
    {D : Set (Fin n → ℝ)} : (liftedConeSet 𝒜 D).Nonempty ↔ D.Nonempty := by
  simp only [Set.Nonempty, mem_liftedConeSet_iff]
  exact ⟨fun ⟨_, x, hx, _⟩ ↦ ⟨fun i ↦ x i.succ, (mem_liftedCone_iff.mp hx).2⟩,
    fun ⟨w, hw⟩ ↦ ⟨_, Fin.cons 1 w, (cons_mem_liftedCone_iff 1 w).mpr ⟨zero_le_one, hw⟩, rfl⟩⟩

/-- When `1 ≤ τ` and `D` is a cone, `liftedConeSet 𝒜 D` is a cone in `Matrix.SymmFrobenius 𝒜`. -/
theorem isCone_liftedConeSet {n τ : ℕ} (hτ : 1 ≤ τ) (𝒜 : Finset (HomogExp n τ))
    {D : Set (Fin n → ℝ)} (hD : IsCone D) : IsCone (liftedConeSet 𝒜 D) := by
  rw [isCone_iff]; intro c hc X hX
  obtain ⟨x, hx, rfl⟩ := mem_liftedConeSet_iff.mp hX
  let r : ℝ := c ^ ((1 : ℝ) / (2 * τ : ℝ))
  refine mem_liftedConeSet_iff.mpr ⟨r • x, isCone_iff.mp (isCone_liftedCone hD) r
    (Real.rpow_nonneg hc _) x hx, ?_⟩
  have hd_ne : (2 * τ : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * τ ≠ 0)
  have hr_pow : r ^ (2 * τ) = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc,
      show ((1 : ℝ) / (2 * τ : ℝ)) * ((2 * τ : ℕ) : ℝ) = 1 by
        push_cast; exact one_div_mul_cancel hd_ne, Real.rpow_one]
  ext α β
  rw [toMatrix_liftedMonomialMatrix_apply, map_smul, Matrix.smul_apply, smul_eq_mul,
    toMatrix_liftedMonomialMatrix_apply, evalExp_smul, evalExp_smul, α.1.2, β.1.2]
  calc (r ^ τ * evalExp x α.1.1) * (r ^ τ * evalExp x β.1.1)
    _ = r ^ (2 * τ) * (evalExp x α.1.1 * evalExp x β.1.1) := by rw [two_mul, pow_add]; ring
    _ = c * (evalExp x α.1.1 * evalExp x β.1.1) := by rw [hr_pow]

/-- Optimal-value equivalence between `COP(K ∩ J)` and the homogenized POP. -/
theorem copOptVal_inter_eq_homogPopOptVal {n τ m : ℕ} (hτ : 1 ≤ τ)
    {𝒜 : Finset (HomogExp n τ)} (he : leadExp n τ ∈ 𝒜) {D : Set (Fin n → ℝ)}
    {f₀ : MvPolynomial (Fin n) ℝ} {f : Fin m → MvPolynomial (Fin n) ℝ}
    {Q0 : Matrix.SymmFrobenius 𝒜} {Q : Fin m → Matrix.SymmFrobenius 𝒜}
    (hQ0 : ∀ x, MvPolynomial.eval x (homogenizePoly (2 * τ) f₀) =
      inner ℝ Q0 (liftedMonomialMatrix 𝒜 x))
    (hQ : ∀ i x, MvPolynomial.eval x (homogenizePoly (2 * τ) (f i)) =
      inner ℝ (Q i) (liftedMonomialMatrix 𝒜 x)) :
    copOptVal (liftedConeSet 𝒜 D ∩ conicSliceSet (liftedConeSet 𝒜 D) Q) Q0 (normMatrix 𝒜 he) =
      homogPopOptVal τ D f₀ f := by
  rw [copOptVal_def, homogPopOptVal_def, infObjVal_def, infObjVal_def]; congr 1; ext z
  refine ⟨?_, ?_⟩
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨⟨hXK, hXJ⟩, hnorm⟩ := mem_copFeasibleSet_iff.mp hX
    obtain ⟨x, hx, rfl⟩ := mem_liftedConeSet_iff.mp hXK
    rw [mem_conicSliceSet_iff] at hXJ; rw [inner_normMatrix_liftedMonomialMatrix] at hnorm
    have hx0 : x 0 = 1 := by
      have ha := (mem_liftedCone_iff.mp hx).1; have hk : 2 * τ ≠ 0 := by omega
      rcases lt_trichotomy (x 0) 1 with h | h | h
      · linarith [pow_lt_one₀ ha h hk]
      · exact h
      · linarith [one_lt_pow₀ h hk]
    exact ⟨x, mem_homogPopFeasibleSet_iff.mpr ⟨hx, hx0, fun i ↦ by rw [hQ i x, hXJ.2 i]⟩,
      by dsimp only; rw [hQ0 x]⟩
  · rintro ⟨x, hx, rfl⟩
    rw [mem_homogPopFeasibleSet_iff] at hx
    have hXK : liftedMonomialMatrix 𝒜 x ∈ liftedConeSet 𝒜 D :=
      mem_liftedConeSet_iff.mpr ⟨x, hx.1, rfl⟩
    have hXJ : liftedMonomialMatrix 𝒜 x ∈ conicSliceSet (liftedConeSet 𝒜 D) Q :=
      mem_conicSliceSet_iff.mpr ⟨subset_convexHull ℝ _ hXK, fun i ↦ by rw [← hQ i x, hx.2.2 i]⟩
    refine ⟨_, mem_copFeasibleSet_iff.mpr ⟨⟨hXK, hXJ⟩, ?_⟩, by dsimp only; rw [← hQ0 x]⟩
    rw [inner_normMatrix_liftedMonomialMatrix, hx.2.1, one_pow]

/-- Optimal-value equivalence between `COP(K ∩ J)` and `(POP)`. -/
theorem copOptVal_inter_eq_popOptVal {n τ m : ℕ} (hτ : 1 ≤ τ)
    {𝒜 : Finset (HomogExp n τ)} (he : leadExp n τ ∈ 𝒜) {D : Set (Fin n → ℝ)}
    {f₀ : MvPolynomial (Fin n) ℝ} {f : Fin m → MvPolynomial (Fin n) ℝ}
    {Q0 : Matrix.SymmFrobenius 𝒜} {Q : Fin m → Matrix.SymmFrobenius 𝒜}
    (hQ0 : ∀ x, MvPolynomial.eval x (homogenizePoly (2 * τ) f₀) =
      inner ℝ Q0 (liftedMonomialMatrix 𝒜 x))
    (hQ : ∀ i x, MvPolynomial.eval x (homogenizePoly (2 * τ) (f i)) =
      inner ℝ (Q i) (liftedMonomialMatrix 𝒜 x)) :
    copOptVal (liftedConeSet 𝒜 D ∩ conicSliceSet (liftedConeSet 𝒜 D) Q) Q0 (normMatrix 𝒜 he) =
      popOptVal D f₀ f :=
  (copOptVal_inter_eq_homogPopOptVal hτ he hQ0 hQ).trans (homogPopOptVal_eq_popOptVal τ D f₀ f)

/-! ### Section 1.2: Convex Conic Tightness and Order-One Specializations -/

private theorem isCone_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hKcone : IsCone K) : IsCone (convexHull ℝ K) :=
  isCone_iff.mpr fun c hc _ hx ↦ by
    obtain ⟨α, _, w, z, hw0, hw1, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
    rw [Finset.smul_sum]
    exact mem_convexHull_of_exists_fintype w (fun a ↦ c • z a) hw0 hw1
      (fun a ↦ isCone_iff.mp hKcone c hc (z a) (hz a))
      (Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _)

private theorem add_mem_conicSliceSet {ι : Type*} [Fintype ι] {m : ℕ}
    {K : Set (Matrix.SymmFrobenius ι)} {Q : Fin m → Matrix.SymmFrobenius ι}
    (hKcone : IsCone K) {X Y : Matrix.SymmFrobenius ι}
    (hX : X ∈ conicSliceSet K Q) (hY : Y ∈ conicSliceSet K Q) : X + Y ∈ conicSliceSet K Q := by
  rw [mem_conicSliceSet_iff] at hX hY ⊢
  refine ⟨?_, fun i ↦ by rw [inner_add_right, hX.2 i, hY.2 i, add_zero]⟩
  have hmid := (convex_convexHull ℝ K)
    (isCone_iff.mp (isCone_convexHull hKcone) 2 (by norm_num) X hX.1)
    (isCone_iff.mp (isCone_convexHull hKcone) 2 (by norm_num) Y hY.1)
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  rwa [smul_smul, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, one_smul] at hmid

private theorem sum_mem_conicSliceSet {ι α : Type*} [Fintype ι] {m : ℕ}
    {K : Set (Matrix.SymmFrobenius ι)} {Q : Fin m → Matrix.SymmFrobenius ι}
    (hKne : K.Nonempty) (hKcone : IsCone K) (s : Finset α)
    (Z : α → Matrix.SymmFrobenius ι) (hZ : ∀ a ∈ s, Z a ∈ conicSliceSet K Q) :
    (∑ a ∈ s, Z a) ∈ conicSliceSet K Q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      obtain ⟨x₀, hx₀⟩ := hKne
      have h0K : (0 : Matrix.SymmFrobenius ι) ∈ K := by
        simpa only [zero_smul] using isCone_iff.mp hKcone 0 le_rfl x₀ hx₀
      rw [Finset.sum_empty, mem_conicSliceSet_iff]
      exact ⟨subset_convexHull ℝ K h0K, fun _ ↦ inner_zero_right _⟩
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact add_mem_conicSliceSet hKcone (hZ a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ hZ b (Finset.mem_insert_of_mem hb))

/-- General conic exactness: if `K` is a nonempty cone, `convexHull ℝ (K ∩ J) = J` for
`J = conicSliceSet K Q`, and `H0` is nonnegative on `K ∩ J`, then `COP(J)` has a finite optimal
value if and only if `COP(J)` and `COP(K ∩ J)` share the same finite optimal value. -/
theorem thm_cop_equiv_conic {ι : Type*} [Fintype ι] {m : ℕ}
    {K : Set (Matrix.SymmFrobenius ι)} {Q : Fin m → Matrix.SymmFrobenius ι}
    {Q0 H0 : Matrix.SymmFrobenius ι} (hKne : K.Nonempty) (hKcone : IsCone K)
    (hB : convexHull ℝ (K ∩ conicSliceSet K Q) = conicSliceSet K Q)
    (hH0_nonneg : ∀ Z ∈ K ∩ conicSliceSet K Q, 0 ≤ inner ℝ H0 Z) :
    (⊥ < copOptVal (conicSliceSet K Q) Q0 H0 ∧ copOptVal (conicSliceSet K Q) Q0 H0 < ⊤) ↔
      (⊥ < copOptVal (conicSliceSet K Q) Q0 H0 ∧
        copOptVal (conicSliceSet K Q) Q0 H0 = copOptVal (K ∩ conicSliceSet K Q) Q0 H0 ∧
        copOptVal (K ∩ conicSliceSet K Q) Q0 H0 < ⊤) := by
  let J := conicSliceSet K Q
  refine ⟨fun ⟨hbot, htop⟩ ↦ ?_, fun ⟨hbot, heq, htopK⟩ ↦ ⟨hbot, heq ▸ htopK⟩⟩
  have hle : copOptVal J Q0 H0 ≤ copOptVal (K ∩ J) Q0 H0 := by
    rw [copOptVal_def, copOptVal_def]
    exact infObjVal_anti _ fun Y hY ↦ by rw [mem_copFeasibleSet_iff] at hY ⊢; exact ⟨hY.1.2, hY.2⟩
  have hbotK : ⊥ < copOptVal (K ∩ J) Q0 H0 := lt_of_lt_of_le hbot hle
  obtain ⟨b, hb⟩ := bot_lt_infObjVal_iff_bddBelow.mp (copOptVal_def J Q0 H0 ▸ hbot)
  have hJ_cone : ∀ c : ℝ, 0 ≤ c → ∀ Y ∈ J, c • Y ∈ J := fun c hc Y hY ↦ by
    rw [mem_conicSliceSet_iff] at hY ⊢
    exact ⟨isCone_iff.mp (isCone_convexHull hKcone) c hc Y hY.1,
      fun i ↦ by rw [real_inner_smul_right, hY.2 i, mul_zero]⟩
  have hge : copOptVal (K ∩ J) Q0 H0 ≤ copOptVal J Q0 H0 := by
    rw [copOptVal_def J Q0 H0, le_infObjVal_iff]; intro X hX
    obtain ⟨hXJ, hXH0⟩ := mem_copFeasibleSet_iff.mp hX
    have hXconv : X ∈ convexHull ℝ (K ∩ J) := by dsimp [J] at hXJ ⊢; rwa [hB]
    obtain ⟨α, _, w, z, hw0, _, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hXconv
    classical
    let Z : α → Matrix.SymmFrobenius ι := fun a ↦ w a • z a
    have hZ_mem : ∀ a, Z a ∈ K ∩ J := fun a ↦
      ⟨isCone_iff.mp hKcone (w a) (hw0 a) _ (hz a).1, hJ_cone (w a) (hw0 a) _ (hz a).2⟩
    let μ : α → ℝ := fun a ↦ inner ℝ H0 (Z a)
    let P : Finset α := Finset.univ.filter fun a ↦ 0 < μ a
    let N : Finset α := Finset.univ.filter fun a ↦ ¬ 0 < μ a
    have hX_split : (∑ a ∈ P, Z a) + (∑ a ∈ N, Z a) = X := by
      simpa only [P, N, Z, Finset.sum_filter_add_sum_filter_not] using hsum
    let R : Matrix.SymmFrobenius ι := ∑ a ∈ N, Z a
    have hR_mem : R ∈ J := sum_mem_conicSliceSet hKne hKcone N Z fun a _ ↦ (hZ_mem a).2
    have hRH0 : inner ℝ H0 R = 0 := by
      rw [inner_sum]; exact Finset.sum_eq_zero fun a ha ↦
        le_antisymm (not_lt.mp (Finset.mem_filter.mp ha).2) (hH0_nonneg _ (hZ_mem a))
    have hRQ0 : 0 ≤ inner ℝ Q0 R := by
      by_contra hneg; push Not at hneg
      have hXb : b ≤ inner ℝ Q0 X := hb ⟨X, hX, rfl⟩
      have hδ : 0 < -inner ℝ Q0 R := neg_pos.mpr hneg
      let t : ℝ := (inner ℝ Q0 X - b + 1) / (-inner ℝ Q0 R)
      have ht : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hδ)
      have hYt : X + t • R ∈ copFeasibleSet J H0 := mem_copFeasibleSet_iff.mpr
        ⟨add_mem_conicSliceSet hKcone hXJ (hJ_cone t ht R hR_mem),
          by rw [inner_add_right, real_inner_smul_right, hXH0, hRH0, mul_zero, add_zero]⟩
      have hYtb : b ≤ inner ℝ Q0 (X + t • R) := hb ⟨X + t • R, hYt, rfl⟩
      rw [inner_add_right, real_inner_smul_right] at hYtb
      have hmul : t * inner ℝ Q0 R = -(inner ℝ Q0 X - b + 1) := by
        rw [show t * inner ℝ Q0 R = -(t * (-inner ℝ Q0 R)) by ring,
          div_mul_cancel₀ _ (ne_of_gt hδ)]
      linarith
    have hP_sum : ∑ a ∈ P, μ a = 1 := by
      have h1 : inner ℝ H0 ((∑ a ∈ P, Z a) + R) = 1 := by rw [hX_split, hXH0]
      rwa [inner_add_right, inner_sum, hRH0, add_zero] at h1
    have hP_ne : P.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hP_sum
      exact zero_ne_one hP_sum
    let W : α → Matrix.SymmFrobenius ι := fun a ↦ (μ a)⁻¹ • Z a
    have hW_feas : ∀ a ∈ P, W a ∈ copFeasibleSet (K ∩ J) H0 := fun a ha ↦ by
      have hpos : 0 < μ a := (Finset.mem_filter.mp ha).2
      refine mem_copFeasibleSet_iff.mpr ⟨⟨isCone_iff.mp hKcone _ (inv_nonneg.mpr (le_of_lt hpos))
        _ (hZ_mem a).1, hJ_cone _ (inv_nonneg.mpr (le_of_lt hpos)) _ (hZ_mem a).2⟩, ?_⟩
      rw [real_inner_smul_right]; exact inv_mul_cancel₀ (ne_of_gt hpos)
    obtain ⟨a₀, ha₀⟩ := hP_ne
    have htopK : copOptVal (K ∩ J) Q0 H0 < ⊤ :=
      copOptVal_def (K ∩ J) Q0 H0 ▸ infObjVal_lt_top_iff_nonempty.mpr ⟨W a₀, hW_feas a₀ ha₀⟩
    cases hζ : copOptVal (K ∩ J) Q0 H0 with
    | bot => rw [hζ] at hbotK; exact False.elim (lt_irrefl _ hbotK)
    | top => rw [hζ] at htopK; exact False.elim (lt_irrefl _ htopK)
    | coe v =>
        refine EReal.coe_le_coe_iff.mpr ?_
        have hv_le : ∀ a ∈ P, μ a * v ≤ inner ℝ Q0 (Z a) := fun a ha ↦ by
          have hpos : 0 < μ a := (Finset.mem_filter.mp ha).2
          have hWa : (v : EReal) ≤ (inner ℝ Q0 (W a) : EReal) := by
            rw [← hζ, copOptVal_def, infObjVal_def]; exact sInf_le ⟨W a, hW_feas a ha, rfl⟩
          have hWa' : v ≤ (μ a)⁻¹ * inner ℝ Q0 (Z a) := by
            simpa only [W, real_inner_smul_right] using EReal.coe_le_coe_iff.mp hWa
          calc μ a * v ≤ μ a * ((μ a)⁻¹ * inner ℝ Q0 (Z a)) :=
                mul_le_mul_of_nonneg_left hWa' (le_of_lt hpos)
            _ = inner ℝ Q0 (Z a) := mul_inv_cancel_left₀ (ne_of_gt hpos) _
        have hsum_le : v ≤ ∑ a ∈ P, inner ℝ Q0 (Z a) := by
          rw [show v = ∑ a ∈ P, μ a * v by rw [← Finset.sum_mul, hP_sum, one_mul]]
          exact Finset.sum_le_sum hv_le
        have hX_obj : inner ℝ Q0 X = (∑ a ∈ P, inner ℝ Q0 (Z a)) + inner ℝ Q0 R := by
          rw [← hX_split, inner_add_right, inner_sum]
        linarith
  have heq : copOptVal J Q0 H0 = copOptVal (K ∩ J) Q0 H0 := le_antisymm hle hge
  exact ⟨hbot, heq, heq ▸ htop⟩

/-- Exactness of the convex conic reformulation `COP(J)` for `K = liftedConeSet 𝒜 D` and
`J = conicSliceSet K Q` when `K` is a nonempty cone and `convexHull ℝ (K ∩ J) = J`. -/
theorem thm_cop_equiv {n τ m : ℕ} {𝒜 : Finset (HomogExp n τ)} (he : leadExp n τ ∈ 𝒜)
    {D : Set (Fin n → ℝ)} {Q0 : Matrix.SymmFrobenius 𝒜} {Q : Fin m → Matrix.SymmFrobenius 𝒜}
    (hKne : (liftedConeSet 𝒜 D).Nonempty) (hKcone : IsCone (liftedConeSet 𝒜 D))
    (hB : convexHull ℝ (liftedConeSet 𝒜 D ∩ conicSliceSet (liftedConeSet 𝒜 D) Q) =
      conicSliceSet (liftedConeSet 𝒜 D) Q) :
    (⊥ < copOptVal (conicSliceSet (liftedConeSet 𝒜 D) Q) Q0 (normMatrix 𝒜 he) ∧
        copOptVal (conicSliceSet (liftedConeSet 𝒜 D) Q) Q0 (normMatrix 𝒜 he) < ⊤) ↔
      (⊥ < copOptVal (conicSliceSet (liftedConeSet 𝒜 D) Q) Q0 (normMatrix 𝒜 he) ∧
        copOptVal (conicSliceSet (liftedConeSet 𝒜 D) Q) Q0 (normMatrix 𝒜 he) =
          copOptVal (liftedConeSet 𝒜 D ∩ conicSliceSet (liftedConeSet 𝒜 D) Q)
            Q0 (normMatrix 𝒜 he) ∧
        copOptVal (liftedConeSet 𝒜 D ∩ conicSliceSet (liftedConeSet 𝒜 D) Q)
          Q0 (normMatrix 𝒜 he) < ⊤) := by
  refine thm_cop_equiv_conic hKne hKcone hB fun Z hZ ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_liftedConeSet_iff.mp hZ.1
  rw [inner_normMatrix_liftedMonomialMatrix]; exact pow_nonneg (mem_liftedCone_iff.mp hx).1 _

/-- End-to-end exactness between `COP(J)` and `(POP)` when `1 ≤ τ`, `D` is a nonempty cone, and
`Q0, Q` represent the degree-`2τ` homogenizations of `f₀, f`. -/
theorem thm_cop_equiv_pop {n τ m : ℕ} (hτ : 1 ≤ τ) {𝒜 : Finset (HomogExp n τ)}
    (he : leadExp n τ ∈ 𝒜) {D : Set (Fin n → ℝ)} (hDne : D.Nonempty) (hD : IsCone D)
    {f₀ : MvPolynomial (Fin n) ℝ} {f : Fin m → MvPolynomial (Fin n) ℝ}
    {Q0 : Matrix.SymmFrobenius 𝒜} {Q : Fin m → Matrix.SymmFrobenius 𝒜}
    (hQ0 : ∀ x, MvPolynomial.eval x (homogenizePoly (2 * τ) f₀) =
      inner ℝ Q0 (liftedMonomialMatrix 𝒜 x))
    (hQ : ∀ i x, MvPolynomial.eval x (homogenizePoly (2 * τ) (f i)) =
      inner ℝ (Q i) (liftedMonomialMatrix 𝒜 x))
    (hB : convexHull ℝ (liftedConeSet 𝒜 D ∩ conicSliceSet (liftedConeSet 𝒜 D) Q) =
      conicSliceSet (liftedConeSet 𝒜 D) Q) :
    (⊥ < copOptVal (conicSliceSet (liftedConeSet 𝒜 D) Q) Q0 (normMatrix 𝒜 he) ∧
        copOptVal (conicSliceSet (liftedConeSet 𝒜 D) Q) Q0 (normMatrix 𝒜 he) < ⊤) ↔
      (⊥ < copOptVal (conicSliceSet (liftedConeSet 𝒜 D) Q) Q0 (normMatrix 𝒜 he) ∧
        copOptVal (conicSliceSet (liftedConeSet 𝒜 D) Q) Q0 (normMatrix 𝒜 he) =
          popOptVal D f₀ f ∧
        popOptVal D f₀ f < ⊤) := by
  rw [← copOptVal_inter_eq_popOptVal hτ he hQ0 hQ]
  exact thm_cop_equiv he (liftedConeSet_nonempty_iff.mpr hDne) (isCone_liftedConeSet hτ 𝒜 hD) hB

/-- If `J` is a convex extreme subset of `convexHull ℝ K`, then `convexHull ℝ (K ∩ J) = J`. -/
theorem convexHull_inter_eq_of_isExtreme {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K J : Set E} (hJconv : Convex ℝ J) (hExt : IsExtreme ℝ (convexHull ℝ K) J) :
    convexHull ℝ (K ∩ J) = J :=
  Set.Subset.antisymm (convexHull_min Set.inter_subset_right hJconv) <|
    (Set.inter_eq_right.mpr hExt.subset).symm.trans_subset (hExt.convexHull_inter_subset .rfl)

/-- `conicSliceSet K Q` is convex for every `K` and `Q`. -/
theorem convex_conicSliceSet {ι : Type*} [Fintype ι] {m : ℕ}
    (K : Set (Matrix.SymmFrobenius ι)) (Q : Fin m → Matrix.SymmFrobenius ι) :
    Convex ℝ (conicSliceSet K Q) := fun _ hX _ hY a b ha hb hab ↦ by
  rw [mem_conicSliceSet_iff] at hX hY ⊢
  refine ⟨(convex_convexHull ℝ K) hX.1 hY.1 ha hb hab, fun i ↦ ?_⟩
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hX.2 i, hY.2 i]; ring

/-- When `conicSliceSet K Q` is an extreme subset of `convexHull ℝ K`, its intersection with `K`
generates `conicSliceSet K Q` as convex hull. -/
theorem convexHull_inter_conicSliceSet_eq_of_isExtreme {ι : Type*} [Fintype ι] {m : ℕ}
    {K : Set (Matrix.SymmFrobenius ι)} {Q : Fin m → Matrix.SymmFrobenius ι}
    (hExt : IsExtreme ℝ (convexHull ℝ K) (conicSliceSet K Q)) :
    convexHull ℝ (K ∩ conicSliceSet K Q) = conicSliceSet K Q :=
  convexHull_inter_eq_of_isExtreme (convex_conicSliceSet K Q) hExt

private theorem exists_eq_single_of_homogExp_one {n : ℕ} (α : HomogExp n 1) :
    ∃ j : Fin (n + 1), α.1 = Finsupp.single j 1 := by
  have hsum : ∑ k : Fin (n + 1), α.1 k = 1 := by simpa only [finsupp_sum_eq_sum_fin] using α.2
  have ⟨j, hj⟩ : ∃ j : Fin (n + 1), α.1 j ≠ 0 := by by_contra! hall; simp [hall] at hsum
  have herase : α.1 j + ∑ k ∈ Finset.univ.erase j, α.1 k = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ j), hsum]
  have hj1 : α.1 j = 1 := by omega
  have hrest0 : ∑ k ∈ Finset.univ.erase j, α.1 k = 0 := by omega
  refine ⟨j, ?_⟩; ext k; by_cases hkj : k = j
  · subst hkj; simp [hj1]
  · simp [hkj, Finset.sum_eq_zero_iff.mp hrest0 k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)]

/-- Canonical bijection `Fin (n + 1) ≃ HomogExp n 1` sending `j` to `e_j`. -/
noncomputable def homogExpOneEquiv (n : ℕ) : Fin (n + 1) ≃ HomogExp n 1 where
  toFun j := ⟨Finsupp.single j 1, by simp⟩
  invFun α := (exists_eq_single_of_homogExp_one α).choose
  left_inv j := by
    have h := (exists_eq_single_of_homogExp_one ⟨Finsupp.single j 1, by simp⟩).choose_spec
    by_contra hne; have hj := DFunLike.congr_fun h j
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hne)] at hj; exact one_ne_zero hj
  right_inv α := Subtype.ext (exists_eq_single_of_homogExp_one α).choose_spec.symm

theorem homogExpOneEquiv_def (n : ℕ) (j : Fin (n + 1)) :
    homogExpOneEquiv n j = ⟨Finsupp.single j 1, by simp⟩ := by dsimp [homogExpOneEquiv]

@[simp] theorem homogExpOneEquiv_val (n : ℕ) (j : Fin (n + 1)) :
    (homogExpOneEquiv n j).1 = Finsupp.single j 1 := by rw [homogExpOneEquiv_def]

@[simp] theorem homogExpOneEquiv_zero (n : ℕ) : homogExpOneEquiv n 0 = leadExp n 1 := by
  ext k; simp [leadExp_def]

/-- Evaluating a single unit exponent `Finsupp.single j 1` extracts coordinate `x j`. -/
@[simp] theorem evalExp_single_one {m : ℕ} (x : Fin m → ℝ) (j : Fin m) :
    evalExp x (Finsupp.single j 1) = x j := by
  rw [evalExp_def, Finset.prod_eq_single j]
  · simp
  · intro k _ hkj; simp [hkj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Evaluating the `j`-th order-one basis exponent `homogExpOneEquiv n j` extracts `x j`. -/
theorem evalExp_homogExpOneEquiv {n : ℕ} (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    evalExp x (homogExpOneEquiv n j).1 = x j := by
  rw [homogExpOneEquiv_val, evalExp_single_one]

private noncomputable def homogExpOneUnivEquiv (n : ℕ) :
    Fin (n + 1) ≃ (Finset.univ : Finset (HomogExp n 1)) :=
  (homogExpOneEquiv n).trans
    ⟨fun α ↦ ⟨α, Finset.mem_univ α⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

private noncomputable def symmFrobeniusCongr {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    Matrix.SymmFrobenius ι ≃ₗᵢ[ℝ] Matrix.SymmFrobenius κ where
  toFun X := Matrix.SymmFrobenius.ofIsSymm (X.toMatrix.submatrix e.symm e.symm)
    (X.isSymm_toMatrix.submatrix e.symm)
  map_add' _ _ := by ext i j; rfl
  map_smul' _ _ := by ext i j; rfl
  invFun Y := Matrix.SymmFrobenius.ofIsSymm (Y.toMatrix.submatrix e e)
    (Y.isSymm_toMatrix.submatrix e)
  left_inv X := by ext i j; simp
  right_inv Y := by ext i j; simp
  norm_map' X := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.SymmFrobenius.norm_eq_sqrt_sum_sq, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      Matrix.submatrix_apply]
    congr 1
    refine (Equiv.sum_comp e.symm fun i ↦ ∑ j : κ, X.toMatrix i (e.symm j) ^ 2).trans ?_
    exact Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp e.symm fun j ↦ X.toMatrix i j ^ 2

/-- Isometric linear equivalence between `Matrix.SymmFrobenius (Fin (n + 1))` and
`Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n 1))`. -/
noncomputable def homogExpOneSymmEquiv (n : ℕ) :
    Matrix.SymmFrobenius (Fin (n + 1)) ≃ₗᵢ[ℝ]
      Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n 1)) :=
  symmFrobeniusCongr (homogExpOneUnivEquiv n)

@[simp] theorem toMatrix_homogExpOneSymmEquiv_symm_apply {n : ℕ}
    (Y : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n 1))) (i j : Fin (n + 1)) :
    ((homogExpOneSymmEquiv n).symm Y).toMatrix i j =
      Y.toMatrix ⟨homogExpOneEquiv n i, Finset.mem_univ _⟩
        ⟨homogExpOneEquiv n j, Finset.mem_univ _⟩ := by
  have h : (symmFrobeniusCongr (homogExpOneUnivEquiv n)
      ((homogExpOneSymmEquiv n).symm Y)).toMatrix
        (homogExpOneUnivEquiv n i) (homogExpOneUnivEquiv n j) =
      ((homogExpOneSymmEquiv n).symm Y).toMatrix i j := by
    simp [symmFrobeniusCongr]
  dsimp [homogExpOneSymmEquiv] at h
  rw [(symmFrobeniusCongr (homogExpOneUnivEquiv n)).apply_symm_apply] at h
  exact h.symm

/-- For `τ = 1` on `Finset.univ`, `consistencySubspace` coincides with the full space `⊤`. -/
theorem consistencySubspace_homogExp_one_eq_top (n : ℕ) :
    consistencySubspace (Finset.univ : Finset (HomogExp n 1)) = ⊤ := by
  rw [Submodule.eq_top_iff']; intro X; rw [mem_consistencySubspace_iff]; intro α β γ δ h
  obtain ⟨i, hi⟩ := exists_eq_single_of_homogExp_one α.1
  obtain ⟨j, hj⟩ := exists_eq_single_of_homogExp_one β.1
  obtain ⟨k, hk⟩ := exists_eq_single_of_homogExp_one γ.1
  obtain ⟨l, hl⟩ := exists_eq_single_of_homogExp_one δ.1
  rw [hi, hj, hk, hl] at h
  have hi_eval := DFunLike.congr_fun h i
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hi_eval
  have hkl : k = i ∨ l = i := by by_contra! hne; simp [hne.1.symm, hne.2.symm] at hi_eval
  rcases hkl with hki | hli
  · subst hki; have hjl := add_left_cancel h
    rw [show α = γ from Subtype.ext (Subtype.ext (hi.trans hk.symm)),
      show β = δ from Subtype.ext (Subtype.ext (hj.trans (hjl.trans hl.symm)))]
  · subst hli; rw [add_comm (Finsupp.single k 1) (Finsupp.single l 1)] at h
    have hjk := add_left_cancel h
    rw [show α = δ from Subtype.ext (Subtype.ext (hi.trans hl.symm)),
      show β = γ from Subtype.ext (Subtype.ext (hj.trans (hjk.trans hk.symm))),
      X.toMatrix_apply_comm]

private theorem monomialBasisVec_homogExp_one_rightInv {n : ℕ}
    (v : EuclideanSpace ℝ (Finset.univ : Finset (HomogExp n 1))) :
    monomialBasisVec (Finset.univ : Finset (HomogExp n 1))
        (fun j ↦ v.ofLp (homogExpOneUnivEquiv n j)) = v := by
  ext α
  have hα := ((homogExpOneUnivEquiv n).apply_symm_apply α).symm
  conv_lhs => rw [hα]
  rw [monomialBasisVec_apply]; change evalExp _ (homogExpOneEquiv n _).1 = _
  rw [evalExp_homogExpOneEquiv, ← hα]

private theorem convexHull_range_outerSelf_eq_psdCone (ι : Type*) [Fintype ι] :
    convexHull ℝ (Set.range (Matrix.SymmFrobenius.outerSelf (n := ι))) =
      (ProperCone.psdCone ι : Set (Matrix.SymmFrobenius ι)) := by
  refine Set.Subset.antisymm (convexHull_min ?_ (ProperCone.psdCone ι).convex) fun X hX ↦ ?_
  · rintro _ ⟨v, rfl⟩; exact ProperCone.outerSelf_mem_psdCone v
  · rw [SetLike.mem_coe, ProperCone.mem_psdCone_iff] at hX
    by_cases hEmpty : IsEmpty ι
    · have _ : IsEmpty ι := hEmpty
      rw [Subsingleton.elim X 0]
      exact subset_convexHull ℝ _ ⟨0, Matrix.SymmFrobenius.outerSelf_zero⟩
    · rw [not_isEmpty_iff] at hEmpty; classical
      open scoped MatrixOrder in
      let R : Matrix ι ι ℝ := CFC.sqrt X.toMatrix
      have hR_symm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg X.toMatrix)).isHermitian
      have hRR : R * R = X.toMatrix := CFC.sqrt_mul_sqrt_self X.toMatrix hX.nonneg
      let v : ι → EuclideanSpace ℝ ι := fun k ↦ WithLp.toLp 2 (fun i ↦ R i k)
      have hX_sum : ∑ k : ι, Matrix.SymmFrobenius.outerSelf (v k) = X := by
        ext i j; rw [← hRR, Matrix.mul_apply, map_sum, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hkj : R j k = R k j := congrFun (congrFun hR_symm k) j
        change R i k * R j k = R i k * R k j; rw [hkj]
      let N : ℝ := Fintype.card ι
      have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
      refine mem_convexHull_of_exists_fintype (fun _ : ι ↦ N⁻¹)
        (fun k : ι ↦ Matrix.SymmFrobenius.outerSelf (√N • v k))
        (fun _ ↦ inv_nonneg.mpr (le_of_lt hN_pos))
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            exact mul_inv_cancel₀ (ne_of_gt hN_pos)) (fun k ↦ ⟨√N • v k, rfl⟩) ?_
      rw [← hX_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.SymmFrobenius.outerSelf_smul, Real.sq_sqrt (le_of_lt hN_pos),
        inv_smul_smul₀ (ne_of_gt hN_pos)]

/-- For `τ = 1`, `𝒜 = Finset.univ`, and `D = Set.univ`, `convexHull ℝ (liftedConeSet 𝒜 D)`
equals `ProperCone.psdCone 𝒜`. -/
theorem convexHull_liftedConeSet_univ_eq_psdCone (n : ℕ) :
    convexHull ℝ (liftedConeSet (Finset.univ : Finset (HomogExp n 1)) Set.univ) =
      (ProperCone.psdCone (Finset.univ : Finset (HomogExp n 1)) :
        Set (Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n 1)))) := by
  let 𝒜1 := (Finset.univ : Finset (HomogExp n 1))
  have hset : liftedConeSet 𝒜1 Set.univ = Set.range (Matrix.SymmFrobenius.outerSelf (n := 𝒜1)) := by
    ext X; rw [mem_liftedConeSet_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨x, _, rfl⟩; exact ⟨monomialBasisVec 𝒜1 x, (liftedMonomialMatrix_def 𝒜1 x).symm⟩
    · rintro ⟨v, rfl⟩
      let x : Fin (n + 1) → ℝ := fun j ↦ v.ofLp (homogExpOneUnivEquiv n j)
      by_cases hx0 : 0 ≤ x 0
      · exact ⟨x, mem_liftedCone_iff.mpr ⟨hx0, Set.mem_univ _⟩,
          by rw [liftedMonomialMatrix_def, monomialBasisVec_homogExp_one_rightInv]⟩
      · refine ⟨-x, mem_liftedCone_iff.mpr ⟨by simp; linarith, Set.mem_univ _⟩, ?_⟩
        have hneg : monomialBasisVec 𝒜1 (-x) = -v := by
          ext α; have hα := ((homogExpOneUnivEquiv n).apply_symm_apply α).symm
          conv_lhs => rw [hα]
          rw [monomialBasisVec_apply]; change evalExp (-x) (homogExpOneEquiv n _).1 = _
          rw [evalExp_homogExpOneEquiv]; simp [x, ← hα]
        rw [liftedMonomialMatrix_def, hneg, Matrix.SymmFrobenius.outerSelf_neg]
  rw [hset, convexHull_range_outerSelf_eq_psdCone]

/-- For `τ = 1`, `𝒜 = Finset.univ`, and `D = nonnegOrthantSet (Fin n)`,
`convexHull ℝ (liftedConeSet 𝒜 D)` equals `cppCone 𝒜`. -/
theorem convexHull_liftedConeSet_nonnegOrthant_eq_cppCone (n : ℕ) :
    convexHull ℝ (liftedConeSet (Finset.univ : Finset (HomogExp n 1)) (nonnegOrthantSet (Fin n))) =
      cppCone (Finset.univ : Finset (HomogExp n 1)) := by
  let 𝒜1 := (Finset.univ : Finset (HomogExp n 1))
  rw [cppCone_def]; congr 1; ext X
  rw [mem_liftedConeSet_iff, liftedCone_nonnegOrthant]; refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨monomialBasisVec 𝒜1 x, fun α ↦ ?_, liftedMonomialMatrix_def 𝒜1 x⟩
    rw [monomialBasisVec_apply, evalExp_def]
    exact Finset.prod_nonneg fun j _ ↦ pow_nonneg (mem_nonnegOrthantSet_iff.mp hx j) _
  · rintro ⟨v, hv, rfl⟩
    exact ⟨fun j ↦ v.ofLp (homogExpOneUnivEquiv n j),
      mem_nonnegOrthantSet_iff.mpr fun j ↦ hv (homogExpOneUnivEquiv n j),
      by rw [liftedMonomialMatrix_def, monomialBasisVec_homogExp_one_rightInv]⟩

/-! ### Section 1.3: Polyhedral-SDP Relaxation Lower Bounds -/

/-- Lifting `w : Fin n → ℝ` via `Fin.cons 1 w` produces a feasible matrix for `(P)` whenever
it satisfies the homogeneous linear/conic constraints. -/
theorem liftedMonomialMatrix_cons_one_mem_polySdpFeasibleSet {n τ m l : ℕ}
    {𝒜 : Finset (HomogExp n τ)} (he : leadExp n τ ∈ 𝒜)
    {Pcone : Set (Matrix.SymmFrobenius 𝒜)} {A : Matrix (Fin m) 𝒜 ℝ}
    {Q : Fin l → Matrix.SymmFrobenius 𝒜} {w : Fin n → ℝ}
    (hQ : ∀ j : Fin l, inner ℝ (Q j) (liftedMonomialMatrix 𝒜 (Fin.cons 1 w)) = 0)
    (hP : liftedMonomialMatrix 𝒜 (Fin.cons 1 w) ∈ Pcone)
    (hA : A * (liftedMonomialMatrix 𝒜 (Fin.cons 1 w)).toMatrix = 0) :
    liftedMonomialMatrix 𝒜 (Fin.cons 1 w) ∈ polySdpFeasibleSet 𝒜 he Pcone A Q := by
  rw [mem_polySdpFeasibleSet_iff]
  refine ⟨?_, hA, hQ, liftedMonomialMatrix_mem_psdCone 𝒜 _, hP,
    liftedMonomialMatrix_mem_consistencySubspace 𝒜 _⟩
  rw [inner_normMatrix_liftedMonomialMatrix, Fin.cons_zero, one_pow]

/-- Lower-bound property $\zeta^{\mathrm{relax}} \le \zeta^*$ of the polyhedral-SDP relaxation. -/
theorem polySdpOptVal_le_popOptVal {n τ m l : ℕ} {𝒜 : Finset (HomogExp n τ)}
    (he : leadExp n τ ∈ 𝒜) {D : Set (Fin n → ℝ)} {f₀ : MvPolynomial (Fin n) ℝ}
    {f : Fin l → MvPolynomial (Fin n) ℝ} {Pcone : Set (Matrix.SymmFrobenius 𝒜)}
    {A : Matrix (Fin m) 𝒜 ℝ} {Q0 : Matrix.SymmFrobenius 𝒜}
    {Q : Fin l → Matrix.SymmFrobenius 𝒜}
    (hQ0 : ∀ x, MvPolynomial.eval x (homogenizePoly (2 * τ) f₀) =
      inner ℝ Q0 (liftedMonomialMatrix 𝒜 x))
    (hQ : ∀ i x, MvPolynomial.eval x (homogenizePoly (2 * τ) (f i)) =
      inner ℝ (Q i) (liftedMonomialMatrix 𝒜 x))
    (hP : ∀ w ∈ popFeasibleSet D f, liftedMonomialMatrix 𝒜 (Fin.cons 1 w) ∈ Pcone)
    (hA : ∀ w ∈ popFeasibleSet D f, A * (liftedMonomialMatrix 𝒜 (Fin.cons 1 w)).toMatrix = 0) :
    polySdpOptVal 𝒜 he Pcone A Q0 Q ≤ popOptVal D f₀ f := by
  rw [popOptVal_def, le_infObjVal_iff]; intro w hw
  have hX := liftedMonomialMatrix_cons_one_mem_polySdpFeasibleSet he
    (fun i ↦ by rw [← hQ i, eval_cons_one_homogenizePoly, (mem_popFeasibleSet_iff.mp hw).2 i])
    (hP w hw) (hA w hw)
  rw [← eval_cons_one_homogenizePoly (2 * τ) f₀ w, hQ0, polySdpOptVal_def, infObjVal_def]
  exact sInf_le ⟨_, hX, rfl⟩

/-- Standard SDP relaxation lower bound (`Pcone = Set.univ` on `D = Set.univ`). -/
theorem sdpOptVal_le_popOptVal {n τ m l : ℕ} {𝒜 : Finset (HomogExp n τ)} (he : leadExp n τ ∈ 𝒜)
    {f₀ : MvPolynomial (Fin n) ℝ} {f : Fin l → MvPolynomial (Fin n) ℝ}
    {A : Matrix (Fin m) 𝒜 ℝ} {Q0 : Matrix.SymmFrobenius 𝒜} {Q : Fin l → Matrix.SymmFrobenius 𝒜}
    (hQ0 : ∀ x, MvPolynomial.eval x (homogenizePoly (2 * τ) f₀) =
      inner ℝ Q0 (liftedMonomialMatrix 𝒜 x))
    (hQ : ∀ i x, MvPolynomial.eval x (homogenizePoly (2 * τ) (f i)) =
      inner ℝ (Q i) (liftedMonomialMatrix 𝒜 x))
    (hA : ∀ w ∈ popFeasibleSet Set.univ f,
      A * (liftedMonomialMatrix 𝒜 (Fin.cons 1 w)).toMatrix = 0) :
    polySdpOptVal 𝒜 he Set.univ A Q0 Q ≤ popOptVal Set.univ f₀ f :=
  polySdpOptVal_le_popOptVal he hQ0 hQ (fun _ _ ↦ Set.mem_univ _) hA

/-- Every lifted monomial matrix on the nonnegative orthant lies in `nonnegSymmCone 𝒜`. -/
theorem liftedMonomialMatrix_mem_nonnegSymmCone {n τ : ℕ} (𝒜 : Finset (HomogExp n τ))
    {x : Fin (n + 1) → ℝ} (hx : x ∈ nonnegOrthantSet (Fin (n + 1))) :
    liftedMonomialMatrix 𝒜 x ∈ nonnegSymmCone 𝒜 :=
  mem_nonnegSymmCone_iff.mpr fun α β ↦ by
    rw [toMatrix_liftedMonomialMatrix_apply, evalExp_def, evalExp_def]
    exact mul_nonneg
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (mem_nonnegOrthantSet_iff.mp hx j) _)
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (mem_nonnegOrthantSet_iff.mp hx j) _)

/-- Doubly-nonnegative (DNN) relaxation lower bound (`Pcone = nonnegSymmCone 𝒜` on
`D = nonnegOrthantSet (Fin n)`). -/
theorem dnnOptVal_le_popOptVal {n τ m l : ℕ} {𝒜 : Finset (HomogExp n τ)} (he : leadExp n τ ∈ 𝒜)
    {f₀ : MvPolynomial (Fin n) ℝ} {f : Fin l → MvPolynomial (Fin n) ℝ}
    {A : Matrix (Fin m) 𝒜 ℝ} {Q0 : Matrix.SymmFrobenius 𝒜} {Q : Fin l → Matrix.SymmFrobenius 𝒜}
    (hQ0 : ∀ x, MvPolynomial.eval x (homogenizePoly (2 * τ) f₀) =
      inner ℝ Q0 (liftedMonomialMatrix 𝒜 x))
    (hQ : ∀ i x, MvPolynomial.eval x (homogenizePoly (2 * τ) (f i)) =
      inner ℝ (Q i) (liftedMonomialMatrix 𝒜 x))
    (hA : ∀ w ∈ popFeasibleSet (nonnegOrthantSet (Fin n)) f,
      A * (liftedMonomialMatrix 𝒜 (Fin.cons 1 w)).toMatrix = 0) :
    polySdpOptVal 𝒜 he (nonnegSymmCone 𝒜) A Q0 Q ≤
      popOptVal (nonnegOrthantSet (Fin n)) f₀ f := by
  refine polySdpOptVal_le_popOptVal he hQ0 hQ (fun w hw ↦ ?_) hA
  refine SetLike.mem_coe.mpr (liftedMonomialMatrix_mem_nonnegSymmCone 𝒜 ?_)
  rw [← liftedCone_nonnegOrthant, cons_mem_liftedCone_iff]
  exact ⟨zero_le_one, (mem_popFeasibleSet_iff.mp hw).1⟩

/-! ### Appendix A: Concrete Quadratic POP, Facial Reduction, and DNN Relaxation -/

/-- Objective polynomial $f_0(w) = w_1^2 + 4 w_1 - w_3^2$ on `Fin 3`. -/
noncomputable def examplePopObj : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.C 4 * MvPolynomial.X 0 - MvPolynomial.X 2 ^ 2

theorem examplePopObj_def :
    examplePopObj =
      MvPolynomial.X 0 ^ 2 + MvPolynomial.C 4 * MvPolynomial.X 0 - MvPolynomial.X 2 ^ 2 := by
  dsimp [examplePopObj]

@[simp] theorem eval_examplePopObj (w : Fin 3 → ℝ) :
    MvPolynomial.eval w examplePopObj = w 0 ^ 2 + 4 * w 0 - w 2 ^ 2 := by
  rw [examplePopObj_def]; simp

/-- First equality constraint polynomial $f_1(w) = (w_2 + w_3 - 1)^2$ on `Fin 3`. -/
noncomputable def examplePopConstraint₁ : MvPolynomial (Fin 3) ℝ :=
  (MvPolynomial.X 1 + MvPolynomial.X 2 - 1) ^ 2

theorem examplePopConstraint₁_def :
    examplePopConstraint₁ = (MvPolynomial.X 1 + MvPolynomial.X 2 - 1) ^ 2 := by
  dsimp [examplePopConstraint₁]

@[simp] theorem eval_examplePopConstraint₁ (w : Fin 3 → ℝ) :
    MvPolynomial.eval w examplePopConstraint₁ = (w 1 + w 2 - 1) ^ 2 := by
  rw [examplePopConstraint₁_def]; simp

/-- Second equality constraint polynomial $f_2(w) = (w_1 - 2)^2 + w_2 (2 w_1 - 3)$ on `Fin 3`. -/
noncomputable def examplePopConstraint₂ : MvPolynomial (Fin 3) ℝ :=
  (MvPolynomial.X 0 - MvPolynomial.C 2) ^ 2 +
    MvPolynomial.X 1 * (MvPolynomial.C 2 * MvPolynomial.X 0 - MvPolynomial.C 3)

theorem examplePopConstraint₂_def :
    examplePopConstraint₂ = (MvPolynomial.X 0 - MvPolynomial.C 2) ^ 2 +
      MvPolynomial.X 1 * (MvPolynomial.C 2 * MvPolynomial.X 0 - MvPolynomial.C 3) := by
  dsimp [examplePopConstraint₂]

@[simp] theorem eval_examplePopConstraint₂ (w : Fin 3 → ℝ) :
    MvPolynomial.eval w examplePopConstraint₂ = (w 0 - 2) ^ 2 + w 1 * (2 * w 0 - 3) := by
  rw [examplePopConstraint₂_def]; simp

/-- Two-element equality constraint family $(f_1, f_2)$ of the quadratic POP example. -/
noncomputable def examplePopConstraints : Fin 2 → MvPolynomial (Fin 3) ℝ :=
  ![examplePopConstraint₁, examplePopConstraint₂]

theorem examplePopConstraints_def :
    examplePopConstraints = ![examplePopConstraint₁, examplePopConstraint₂] := by
  dsimp [examplePopConstraints]

@[simp] theorem examplePopConstraints_zero : examplePopConstraints 0 = examplePopConstraint₁ := by
  dsimp [examplePopConstraints]

@[simp] theorem examplePopConstraints_one : examplePopConstraints 1 = examplePopConstraint₂ := by
  dsimp [examplePopConstraints]

/-- Row vector matrix $A = [-1, 0, 1, 1] \in \mathbb{R}^{1 \times 4}$ defining $A X = 0$. -/
def exampleA : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of ![![(-1 : ℝ), 0, 1, 1]]

theorem exampleA_def : exampleA = Matrix.of ![![(-1 : ℝ), 0, 1, 1]] := by dsimp [exampleA]

/-- Symmetric objective matrix $Q^0 \in \mathbb{S}^4$ of the quadratic POP example. -/
def exampleQ0 : Matrix.SymmFrobenius (Fin 4) :=
  Matrix.SymmFrobenius.ofIsSymm !![(0 : ℝ), 2, 0, 0; 2, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1]
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)

theorem exampleQ0_def :
    exampleQ0.toMatrix = !![(0 : ℝ), 2, 0, 0; 2, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1] := by
  dsimp [exampleQ0]; exact Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _

/-- Rank-one PSD constraint matrix $Q^1 = A^\top A \in \mathbb{S}_+^4$. -/
def exampleQ1 : Matrix.SymmFrobenius (Fin 4) := bmOuter exampleAᵀ

theorem exampleQ1_def : exampleQ1 = bmOuter exampleAᵀ := by dsimp [exampleQ1]

@[simp] theorem toMatrix_exampleQ1 : exampleQ1.toMatrix = exampleAᵀ * exampleA := by
  rw [exampleQ1_def, toMatrix_bmOuter, Matrix.transpose_transpose]

/-- Symmetric constraint matrix $Q^2 \in \mathbb{S}^4$ of the quadratic POP example. -/
noncomputable def exampleQ2 : Matrix.SymmFrobenius (Fin 4) :=
  Matrix.SymmFrobenius.ofIsSymm
    !![(4 : ℝ), -2, -(3 / 2 : ℝ), 0; -2, 1, 1, 0; -(3 / 2 : ℝ), 1, 0, 0; 0, 0, 0, 0]
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)

theorem exampleQ2_def :
    exampleQ2.toMatrix =
      !![(4 : ℝ), -2, -(3 / 2 : ℝ), 0; -2, 1, 1, 0; -(3 / 2 : ℝ), 1, 0, 0; 0, 0, 0, 0] := by
  dsimp [exampleQ2]; exact Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _

/-- Normalization matrix $H^0 = E_{0,0} \in \mathbb{S}^4$. -/
noncomputable def exampleH0 : Matrix.SymmFrobenius (Fin 4) :=
  Matrix.SymmFrobenius.symmSingle 0 0

theorem exampleH0_def : exampleH0 = Matrix.SymmFrobenius.symmSingle 0 0 := by dsimp [exampleH0]

/-- Quadratic representation $(1, w)^\top Q^0 (1, w) = f_0(w)$ on $\mathbb{R}^3$. -/
theorem exampleQ0_quad_eq_eval (w : Fin 3 → ℝ) :
    Fin.cons 1 w ⬝ᵥ (exampleQ0.toMatrix *ᵥ Fin.cons 1 w) = MvPolynomial.eval w examplePopObj := by
  simp only [exampleQ0_def, eval_examplePopObj, dotProduct, Matrix.mulVec, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Fin.cons_zero, Fin.cons_succ, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]; ring

/-- Quadratic representation $(1, w)^\top Q^1 (1, w) = f_1(w)$ on $\mathbb{R}^3$. -/
theorem exampleQ1_quad_eq_eval (w : Fin 3 → ℝ) :
    Fin.cons 1 w ⬝ᵥ (exampleQ1.toMatrix *ᵥ Fin.cons 1 w) =
      MvPolynomial.eval w examplePopConstraint₁ := by
  simp only [toMatrix_exampleQ1, exampleA_def, eval_examplePopConstraint₁, dotProduct,
    Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.cons_zero, Fin.cons_succ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]; ring

/-- Quadratic representation $(1, w)^\top Q^2 (1, w) = f_2(w)$ on $\mathbb{R}^3$. -/
theorem exampleQ2_quad_eq_eval (w : Fin 3 → ℝ) :
    Fin.cons 1 w ⬝ᵥ (exampleQ2.toMatrix *ᵥ Fin.cons 1 w) =
      MvPolynomial.eval w examplePopConstraint₂ := by
  simp only [exampleQ2_def, eval_examplePopConstraint₂, dotProduct, Matrix.mulVec,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero, Fin.cons_succ, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]; ring

/-- General facial equivalence: for `X ∈ ProperCone.psdCone ι`, `inner ℝ (bmOuter Aᵀ) X = 0` iff
`A * X.toMatrix = 0`. -/
theorem inner_bmOuter_transpose_eq_zero_iff {m ι : Type*} [Fintype m] [Fintype ι]
    (A : Matrix m ι ℝ) {X : Matrix.SymmFrobenius ι} (hX : X ∈ ProperCone.psdCone ι) :
    inner ℝ (bmOuter Aᵀ) X = 0 ↔ A * X.toMatrix = 0 := by
  rw [ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone (bmOuter_mem_psdCone Aᵀ) hX,
    toMatrix_bmOuter, Matrix.transpose_transpose]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [Matrix.mul_assoc, h, Matrix.mul_zero]⟩
  have hsq : (A * X.toMatrix)ᵀ * (A * X.toMatrix) = 0 := by
    rw [Matrix.transpose_mul, X.transpose_toMatrix, Matrix.mul_assoc,
      ← Matrix.mul_assoc Aᵀ A X.toMatrix, h, Matrix.mul_zero]
  ext i j
  have hdiag : ((A * X.toMatrix)ᵀ * (A * X.toMatrix)) j j = 0 := by rw [hsq]; rfl
  rw [Matrix.mul_apply] at hdiag
  have hsum : ∑ k : m, (A * X.toMatrix) k j ^ 2 = 0 := by
    simpa only [Matrix.transpose_apply, sq] using hdiag
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i))

/-- Facial equivalence $\langle Q^1, X \rangle = 0 \iff A X = 0$ for $X \in \mathbb{S}_+^4$. -/
theorem inner_exampleQ1_eq_zero_iff {X : Matrix.SymmFrobenius (Fin 4)}
    (hX : X ∈ ProperCone.psdCone (Fin 4)) :
    inner ℝ exampleQ1 X = 0 ↔ exampleA * X.toMatrix = 0 := by
  rw [exampleQ1_def]; exact inner_bmOuter_transpose_eq_zero_iff exampleA hX

/-- Optimal value $\zeta^{\mathrm{DNN}}$ of the $4 \times 4$ DNN relaxation for the quadratic POP
example via `polySdpOptVal` on `𝒜 = Finset.univ` (`τ = 1`). -/
noncomputable def exampleDnnOptVal : EReal :=
  let 𝒜1 := (Finset.univ : Finset (HomogExp 3 1))
  polySdpOptVal 𝒜1 (Finset.mem_univ (leadExp 3 1)) (nonnegSymmCone 𝒜1)
    (exampleA.submatrix id (homogExpOneUnivEquiv 3).symm)
    (homogExpOneSymmEquiv 3 exampleQ0) (fun _ : Fin 1 ↦ homogExpOneSymmEquiv 3 exampleQ2)

@[simp] private theorem toMatrix_homogExpOneSymmEquiv {n : ℕ}
    (X : Matrix.SymmFrobenius (Fin (n + 1))) :
    (homogExpOneSymmEquiv n X).toMatrix =
      X.toMatrix.submatrix (homogExpOneUnivEquiv n).symm (homogExpOneUnivEquiv n).symm := by
  dsimp [homogExpOneSymmEquiv, symmFrobeniusCongr]

/-- Coordinate identification of `exampleDnnOptVal` on `Matrix.SymmFrobenius (Fin 4)`, omitting
the redundant order-one consistency constraint via `consistencySubspace_homogExp_one_eq_top`. -/
theorem exampleDnnOptVal_eq_fin4 :
    exampleDnnOptVal = infObjVal (fun Y ↦ inner ℝ exampleQ0 Y)
      {Y | inner ℝ exampleH0 Y = 1 ∧ exampleA * Y.toMatrix = 0 ∧ inner ℝ exampleQ2 Y = 0 ∧
        Y ∈ ProperCone.psdCone (Fin 4) ∧ Y ∈ nonnegSymmCone (Fin 4)} := by
  dsimp [exampleDnnOptVal]; rw [polySdpOptVal_def, infObjVal_def, infObjVal_def]
  congr 1; ext z
  let e3 := homogExpOneUnivEquiv 3
  let S := homogExpOneSymmEquiv 3
  have hcons := consistencySubspace_homogExp_one_eq_top 3
  have he0 : e3 0 = ⟨leadExp 3 1, Finset.mem_univ _⟩ := Subtype.ext (homogExpOneEquiv_zero 3)
  have hiff : ∀ Y : Matrix.SymmFrobenius (Fin 4),
      S Y ∈ polySdpFeasibleSet Finset.univ (Finset.mem_univ (leadExp 3 1))
        (nonnegSymmCone (Finset.univ : Finset (HomogExp 3 1)))
        (exampleA.submatrix id e3.symm) (fun _ : Fin 1 ↦ S exampleQ2) ↔
      (inner ℝ exampleH0 Y = 1 ∧ exampleA * Y.toMatrix = 0 ∧ inner ℝ exampleQ2 Y = 0 ∧
        Y ∈ ProperCone.psdCone (Fin 4) ∧ Y ∈ nonnegSymmCone (Fin 4)) := fun Y ↦ by
    rw [mem_polySdpFeasibleSet_iff, SetLike.mem_coe, hcons]
    have h1 : inner ℝ (normMatrix Finset.univ (Finset.mem_univ (leadExp 3 1))) (S Y) =
        inner ℝ exampleH0 Y := by
      rw [inner_normMatrix_eq_apply, exampleH0_def, Matrix.SymmFrobenius.inner_symmSingle_self_left,
        ← he0]
      simp [S, e3]
    have h2 : exampleA.submatrix id e3.symm * (S Y).toMatrix = 0 ↔ exampleA * Y.toMatrix = 0 := by
      refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ Matrix.ext fun i α ↦ ?_⟩
      · have hc := congrFun (congrFun h i) (e3 j)
        simp only [Matrix.zero_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq] at hc ⊢
        rw [← hc, ← Equiv.sum_comp e3 fun α ↦ exampleA i (e3.symm α) * (S Y).toMatrix α (e3 j)]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [S, e3]
      · have hc := congrFun (congrFun h i) (e3.symm α)
        simp only [Matrix.zero_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq] at hc ⊢
        rw [← hc, ← Equiv.sum_comp e3 fun β ↦ exampleA i (e3.symm β) * (S Y).toMatrix β α]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [S, e3]
    have h3 : (∀ _ : Fin 1, inner ℝ (S exampleQ2) (S Y) = 0) ↔ inner ℝ exampleQ2 Y = 0 := by
      simp [S.inner_map_map]
    have h4 : S Y ∈ ProperCone.psdCone _ ↔ Y ∈ ProperCone.psdCone (Fin 4) := by
      simp only [ProperCone.mem_psdCone_iff, S, toMatrix_homogExpOneSymmEquiv]
      refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix _⟩
      have h' := h.submatrix e3
      simpa [e3] using h'
    have h5 : S Y ∈ nonnegSymmCone _ ↔ Y ∈ nonnegSymmCone (Fin 4) := by
      simp only [mem_nonnegSymmCone_iff, S, toMatrix_homogExpOneSymmEquiv, Matrix.submatrix_apply]
      exact ⟨fun h i j ↦ by simpa [e3] using h (e3 i) (e3 j),
        fun h α β ↦ h (e3.symm α) (e3.symm β)⟩
    rw [h1, h2, h3, h4, h5]; exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_iff_left Submodule.mem_top
  refine ⟨fun ⟨X, hX, hz⟩ ↦ ?_, fun ⟨Y, hY, hz⟩ ↦ ⟨S Y, (hiff Y).mpr hY, ?_⟩⟩
  · refine ⟨S.symm X, (hiff (S.symm X)).mp (by rwa [S.apply_symm_apply]), ?_⟩
    dsimp only at hz ⊢; rw [← hz, show inner ℝ (S exampleQ0) X = inner ℝ exampleQ0 (S.symm X) by
      conv_lhs => rw [← S.apply_symm_apply X]
      exact S.inner_map_map exampleQ0 (S.symm X)]
  · dsimp only at hz ⊢; rwa [S.inner_map_map]

/-- Concrete feasible witness `w = (2, 0, 1)` for the quadratic POP example in $\mathbb{R}_+^3$. -/
theorem exampleWitness_mem_popFeasibleSet :
    (![2, 0, 1] : Fin 3 → ℝ) ∈
      popFeasibleSet (nonnegOrthantSet (Fin 3)) examplePopConstraints := by
  rw [mem_popFeasibleSet_iff, mem_nonnegOrthantSet_iff]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> simp⟩

/-- Non-vacuity and finite optimal-value bounds $-\infty < \zeta^{\mathrm{DNN}} \le \zeta^* <
\infty$ for the quadratic POP example and its DNN relaxation. -/
theorem exampleDnnOptVal_bounds :
    ⊥ < exampleDnnOptVal ∧
      exampleDnnOptVal ≤ popOptVal (nonnegOrthantSet (Fin 3)) examplePopObj examplePopConstraints ∧
      popOptVal (nonnegOrthantSet (Fin 3)) examplePopObj examplePopConstraints < ⊤ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [exampleDnnOptVal_eq_fin4, bot_lt_infObjVal_iff_bddBelow]
    refine ⟨-1, ?_⟩; rintro _ ⟨Y, ⟨hH0, hAY, _, _, hnn⟩, rfl⟩
    rw [exampleH0_def, Matrix.SymmFrobenius.inner_symmSingle_self_left] at hH0
    have hAY0 : (exampleA * Y.toMatrix) 0 0 = 0 := by rw [hAY]; rfl
    have hAY3 : (exampleA * Y.toMatrix) 0 3 = 0 := by rw [hAY]; rfl
    have hsucc2 : ((2 : Fin 3).succ : Fin 4) = 3 := rfl
    simp only [exampleA_def, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ] at hAY0 hAY3
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hsucc2] at hAY0 hAY3
    have hY30 := Y.toMatrix_apply_comm 3 0
    rw [mem_nonnegSymmCone_iff] at hnn
    have h01 := hnn 0 1; have h10 := hnn 1 0; have h11 := hnn 1 1
    have h20 := hnn 2 0; have h23 := hnn 2 3
    change -1 ≤ inner ℝ exampleQ0 Y; rw [Matrix.SymmFrobenius.inner_eq_sum]
    simp only [exampleQ0_def, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hsucc2]; linarith
  · rw [exampleDnnOptVal_eq_fin4, popOptVal_def, le_infObjVal_iff]; intro w hw
    obtain ⟨hw_nn, hfc⟩ := mem_popFeasibleSet_iff.mp hw
    have hf1 : MvPolynomial.eval w examplePopConstraint₁ = 0 := by simpa using hfc 0
    have hf2 : MvPolynomial.eval w examplePopConstraint₂ = 0 := by simpa using hfc 1
    let Y := Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 (Fin.cons 1 w))
    have hY_psd := ProperCone.outerSelf_mem_psdCone (WithLp.toLp 2 (Fin.cons 1 w))
    have hY_feas : inner ℝ exampleH0 Y = 1 ∧ exampleA * Y.toMatrix = 0 ∧ inner ℝ exampleQ2 Y = 0 ∧
        Y ∈ ProperCone.psdCone (Fin 4) ∧ Y ∈ nonnegSymmCone (Fin 4) := by
      refine ⟨?_, ?_, ?_, hY_psd, mem_nonnegSymmCone_iff.mpr fun i j ↦ ?_⟩
      · rw [exampleH0_def, Matrix.SymmFrobenius.inner_symmSingle_self_left]; simp [Y]
      · refine (inner_exampleQ1_eq_zero_iff hY_psd).mp ?_
        rw [Matrix.SymmFrobenius.inner_outerSelf_right, WithLp.ofLp_toLp, exampleQ1_quad_eq_eval,
          hf1]
      · rw [Matrix.SymmFrobenius.inner_outerSelf_right, WithLp.ofLp_toLp, exampleQ2_quad_eq_eval,
          hf2]
      · have hx := (liftedCone_nonnegOrthant 3 ▸ (cons_mem_liftedCone_iff 1 w).mpr
          ⟨zero_le_one, hw_nn⟩)
        exact mul_nonneg (mem_nonnegOrthantSet_iff.mp hx i) (mem_nonnegOrthantSet_iff.mp hx j)
    have hobj : MvPolynomial.eval w examplePopObj = inner ℝ exampleQ0 Y := by
      rw [Matrix.SymmFrobenius.inner_outerSelf_right, WithLp.ofLp_toLp, exampleQ0_quad_eq_eval]
    rw [hobj, infObjVal_def]; exact sInf_le ⟨Y, hY_feas, rfl⟩
  · rw [popOptVal_def, infObjVal_lt_top_iff_nonempty]
    exact ⟨![2, 0, 1], exampleWitness_mem_popFeasibleSet⟩

end Papers.arxiv_2512_06359

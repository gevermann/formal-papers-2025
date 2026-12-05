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
public import Papers.arxiv_2512_06359.ConicReformulation
public import Papers.arxiv_2512_06359.SlackReformulation
public import PaperLib.Optimization.SumOfSquares.FlatTruncation

/-!
# Moment-SOS Relaxations for Equality and Nonnegativity POPs

This module formalizes Section 2.2 (`\label{subsec-mom-sos-relax}`,
`\eqref{eq-POPE}`–`\eqref{eq-POPN-SQ}`, Figure 2a–c) of Di Hou, Tianyun Tang, and Kim-Chuan Toh,
*A Low-rank Augmented Lagrangian Method for Polyhedral-SDP and Moment-SOS Relaxations of Polynomial
Optimization* (`arXiv:2512.06359v1`), inside `Papers.arxiv_2512_06359` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Moment and localizing operators**: bounded-degree exponent splitting
  (`exists_boundedDegreeIndex_add_eq`), canonical Riesz functional and moment-matrix consistency
  bridge (`rieszMapOfConsistent`, `momentMatrix_rieszMapOfConsistent`, `homogMomentSymm`), and
  localizing symmetric operator (`momentLocalizingSymm`).
- **Subsection 2.2.1 (`\eqref{eq-POPE}`, `\eqref{eq-SOSE}`, `\eqref{eq-POPE-R}`)**:
  redundant monomial-multiplier family (`redundantEqFamily`), POP equivalence
  (`popOptVal_redundantEqFamily`), `(SOS_e)`-to-`(SDP_e^R)` coincidence
  (`sosEqOptVal_eq_polySdpOptVal`), symmetric representation existence
  (`exists_redundantEq_symmFrobenius_rep`), and lower bound (`sosEqOptVal_le_popOptVal`).
- **Subsection 2.2.2 (`\eqref{eq-POPN}`–`\eqref{eq-POPN-SQ}`, Figure 2c)**:
  squared-variable substitution (`sqSubstPoly`, `popOptVal_sqSubstPoly`), doubled-exponent
  polyhedral-SDP equivalence (`doubleHomogExpSet`, `polySdpOptVal_doubleHomogExpSet`,
  `inner_doubleSymmEquiv_liftedMonomialMatrix`, `polySdpOptVal_doubleHomogExpSet_le_popOptVal`),
  order-one `(SDP_n^R)` vs `(SOS_n)` comparison (`sosNonnegOptVal_one_le_sdpNonnegOptVal_one`),
  and concrete strict-tightness witness (`exists_sosNonnegOptVal_one_lt_sdpNonnegOptVal_one`).
-/

public section

namespace Papers.arxiv_2512_06359

open scoped Matrix
open Optimization.SumOfSquares

/-! ### Section 2.2: Moment-SOS Hierarchy, Riesz Map, and Localizing Matrices -/

private theorem eq_zero_of_finsupp_degree_eq_zero {σ : Type*} {α : σ →₀ ℕ}
    (hdeg : α.degree = 0) : α = 0 := by
  ext s; by_contra hs
  exact hs (Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finsupp.mem_support_iff.mpr hs)).trans_eq hdeg))

private theorem exists_finsupp_split_two_mul {σ : Type*} (d : ℕ) :
    ∀ m : ℕ, ∀ γ : σ →₀ ℕ, γ.degree = m → m ≤ 2 * d →
      ∃ α β : σ →₀ ℕ, α + β = γ ∧ α.degree ≤ d ∧ β.degree ≤ d
  | 0, γ, hdeg, _ => ⟨0, 0, by simp [eq_zero_of_finsupp_degree_eq_zero hdeg], by simp, by simp⟩
  | m + 1, γ, hdeg, hle => by
      classical
      have hne : γ ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hdeg; omega
      obtain ⟨s, hs⟩ : ∃ s : σ, γ s ≠ 0 := by by_contra! hall; exact hne (Finsupp.ext hall)
      have hadd : Finsupp.single s 1 + (γ - Finsupp.single s 1) = γ := by
        ext t; by_cases hts : t = s <;> simp [hts]; omega
      have hdeg' : (γ - Finsupp.single s 1).degree = m := by
        have h := congrArg Finsupp.degree hadd
        rw [map_add, Finsupp.degree_single, hdeg] at h; omega
      obtain ⟨α, β, hEq, hα, hβ⟩ := exists_finsupp_split_two_mul d m _ hdeg' (by omega)
      have hsum : α.degree + β.degree = m := by rw [← map_add, hEq, hdeg']
      by_cases hαlt : α.degree < d
      · exact ⟨α + Finsupp.single s 1, β, by rw [← hadd, ← hEq]; abel,
          by rw [map_add, Finsupp.degree_single]; omega, hβ⟩
      · exact ⟨α, β + Finsupp.single s 1, by rw [← hadd, ← hEq]; abel,
          hα, by rw [map_add, Finsupp.degree_single]; omega⟩

/-- Every multi-index of degree at most `2 * d` splits as a sum of two multi-indices of degree at
most `d`. -/
theorem exists_boundedDegreeIndex_add_eq {σ : Type*} {d : ℕ}
    (γ : BoundedDegreeIndex σ (2 * d)) :
    ∃ α β : BoundedDegreeIndex σ d, α.1 + β.1 = γ.1 :=
  let ⟨α, β, hEq, hα, hβ⟩ := exists_finsupp_split_two_mul d γ.1.degree γ.1 rfl γ.2
  ⟨⟨α, hα⟩, ⟨β, hβ⟩, hEq⟩

theorem fin_homog_sum_eq {n τ : ℕ} (α : HomogExp n τ) :
    α.1 0 + ∑ i : Fin n, α.1 i.succ = τ := by
  have h := α.2; rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_succ] at h

/-- Explicit equivalence between `(Finset.univ : Finset (HomogExp n τ))` and
`BoundedDegreeIndex (Fin n) τ`. -/
noncomputable def homogUnivBoundedEquiv (n τ : ℕ) :
    (Finset.univ : Finset (HomogExp n τ)) ≃ BoundedDegreeIndex (Fin n) τ where
  toFun α := ⟨Finsupp.equivFunOnFinite.symm (fun i : Fin n ↦ α.1.1 i.succ), by
    rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _)
      (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)]
    have h := fin_homog_sum_eq α.1; simp; omega⟩
  invFun β := ⟨⟨liftHomogExp τ β.1, sum_liftHomogExp β.2⟩, Finset.mem_univ _⟩
  left_inv α := Subtype.ext <| Subtype.ext <| Finsupp.ext fun j ↦ Fin.cases (by
    rw [liftHomogExp_zero, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    have h := fin_homog_sum_eq α.1; simp; omega) (fun _ ↦ by simp) j
  right_inv β := by ext; simp

@[simp] theorem homogUnivBoundedEquiv_apply_val {n τ : ℕ}
    (α : (Finset.univ : Finset (HomogExp n τ))) (i : Fin n) :
    (homogUnivBoundedEquiv n τ α).1 i = α.1.1 i.succ := by dsimp [homogUnivBoundedEquiv]

@[simp] theorem homogUnivBoundedEquiv_symm_val {n τ : ℕ}
    (β : BoundedDegreeIndex (Fin n) τ) :
    ((homogUnivBoundedEquiv n τ).symm β).1.1 = liftHomogExp τ β.1 := by
  dsimp [homogUnivBoundedEquiv]

@[simp] theorem homogUnivBoundedEquiv_symm_zero (n τ : ℕ) :
    (homogUnivBoundedEquiv n τ).symm ⟨0, by simp⟩ = ⟨leadExp n τ, Finset.mem_univ _⟩ := by
  apply Subtype.ext; apply Subtype.ext; ext j; rw [homogUnivBoundedEquiv_symm_val]
  refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [leadExp_def]

theorem liftHomogExp_add_eq_iff {n τ : ℕ}
    (β₁ β₂ γ₁ γ₂ : BoundedDegreeIndex (Fin n) τ) :
    liftHomogExp τ β₁.1 + liftHomogExp τ β₂.1 = liftHomogExp τ γ₁.1 + liftHomogExp τ γ₂.1 ↔
      β₁.1 + β₂.1 = γ₁.1 + γ₂.1 := by
  refine ⟨fun h ↦ Finsupp.ext fun i ↦ ?_, fun h ↦ Finsupp.ext fun q ↦ ?_⟩
  · simpa only [Finsupp.add_apply, liftHomogExp_succ] using DFunLike.congr_fun h i.succ
  · refine Fin.cases ?_ (fun i ↦ ?_) q
    · simp only [Finsupp.add_apply, liftHomogExp_zero]
      have hdeg := congrArg Finsupp.degree h; rw [map_add, map_add] at hdeg
      change (τ - β₁.1.degree) + (τ - β₂.1.degree) = (τ - γ₁.1.degree) + (τ - γ₂.1.degree)
      have := β₁.2; have := β₂.2; have := γ₁.2; have := γ₂.2; omega
    · simpa only [Finsupp.add_apply, liftHomogExp_succ] using DFunLike.congr_fun h i

private noncomputable def consistentMomentSeq {n τ : ℕ}
    (X : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ)))
    (γ : BoundedDegreeIndex (Fin n) (2 * τ)) : ℝ :=
  X.toMatrix ((homogUnivBoundedEquiv n τ).symm (exists_boundedDegreeIndex_add_eq γ).choose)
    ((homogUnivBoundedEquiv n τ).symm (exists_boundedDegreeIndex_add_eq γ).choose_spec.choose)

private theorem consistentMomentSeq_eq_of_add {n τ : ℕ}
    {X : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ))}
    (hX : X ∈ consistencySubspace Finset.univ)
    {γ : BoundedDegreeIndex (Fin n) (2 * τ)}
    {α β : BoundedDegreeIndex (Fin n) τ} (hadd : α.1 + β.1 = γ.1) :
    consistentMomentSeq X γ =
      X.toMatrix ((homogUnivBoundedEquiv n τ).symm α) ((homogUnivBoundedEquiv n τ).symm β) := by
  refine mem_consistencySubspace_iff.mp hX _ _ _ _ ?_
  simp only [homogUnivBoundedEquiv_symm_val, liftHomogExp_add_eq_iff]
  exact ((exists_boundedDegreeIndex_add_eq γ).choose_spec.choose_spec).trans hadd.symm

/-- Canonical Riesz linear functional on `MvPolynomial (Fin n) ℝ` induced by a lifted matrix `X`
on `HomogExp n τ`. -/
noncomputable def rieszMapOfConsistent {n τ : ℕ}
    (X : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ))) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ :=
  truncatedRieszMap τ (consistentMomentSeq X)

theorem rieszMapOfConsistent_add {n τ : ℕ}
    (X Y : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ))) :
    rieszMapOfConsistent (X + Y) = rieszMapOfConsistent X + rieszMapOfConsistent Y := by
  ext p; simp only [LinearMap.comp_apply, AddMonoidAlgebra.lsingle_apply, LinearMap.add_apply,
    rieszMapOfConsistent, truncatedRieszMap_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun γ _ ↦ by simp [consistentMomentSeq, mul_add]

theorem rieszMapOfConsistent_smul {n τ : ℕ} (c : ℝ)
    (X : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ))) :
    rieszMapOfConsistent (c • X) = c • rieszMapOfConsistent X := by
  ext p; simp only [LinearMap.comp_apply, AddMonoidAlgebra.lsingle_apply, LinearMap.smul_apply,
    smul_eq_mul, rieszMapOfConsistent, truncatedRieszMap_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun γ _ ↦ by simp [consistentMomentSeq]; ring

/-- Evaluating `rieszMapOfConsistent X` at `1` equals `⟪normMatrix, X⟫`. -/
@[simp] theorem rieszMapOfConsistent_one {n τ : ℕ}
    (X : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ))) :
    rieszMapOfConsistent X 1 =
      inner ℝ (normMatrix Finset.univ (Finset.mem_univ (leadExp n τ))) X := by
  rw [rieszMapOfConsistent, truncatedRieszMap_one, consistentMomentSeq, inner_normMatrix_eq_apply]
  let z2 : BoundedDegreeIndex (Fin n) (2 * τ) := ⟨0, by simp⟩
  let l := (exists_boundedDegreeIndex_add_eq z2).choose
  let r := (exists_boundedDegreeIndex_add_eq z2).choose_spec.choose
  have hsum : l.1 + r.1 = z2.1 := (exists_boundedDegreeIndex_add_eq z2).choose_spec.choose_spec
  have h0 : ∀ i, l.1 i = 0 ∧ r.1 i = 0 := fun i ↦ by
    have hi := DFunLike.congr_fun hsum i
    have hzi : z2.1 i = 0 := by simp [z2]
    rw [Finsupp.add_apply, hzi, Nat.add_eq_zero_iff] at hi; exact hi
  have hl : l = ⟨0, by simp⟩ := Subtype.ext (Finsupp.ext fun i ↦ (h0 i).1)
  have hr : r = ⟨0, by simp⟩ := Subtype.ext (Finsupp.ext fun i ↦ (h0 i).2)
  change X.toMatrix ((homogUnivBoundedEquiv n τ).symm l) ((homogUnivBoundedEquiv n τ).symm r) = _
  rw [hl, hr, homogUnivBoundedEquiv_symm_zero]

/-- For `X ∈ consistencySubspace Finset.univ`, `momentMatrix τ (rieszMapOfConsistent X)`
coincides with `X.toMatrix` under `homogUnivBoundedEquiv`. -/
theorem momentMatrix_rieszMapOfConsistent {n τ : ℕ}
    {X : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ))}
    (hX : X ∈ consistencySubspace Finset.univ) (α β : BoundedDegreeIndex (Fin n) τ) :
    momentMatrix τ (rieszMapOfConsistent X) α β =
      X.toMatrix ((homogUnivBoundedEquiv n τ).symm α) ((homogUnivBoundedEquiv n τ).symm β) := by
  rw [rieszMapOfConsistent, momentMatrix_truncatedRieszMap_apply]
  exact consistentMomentSeq_eq_of_add hX rfl

/-- Lifts a Riesz linear functional `L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ` to a symmetric matrix in
`Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ))` via `momentMatrix τ L`. -/
noncomputable def homogMomentSymm (n τ : ℕ) (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) :
    Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ)) :=
  (symmFrobeniusCongr (homogUnivBoundedEquiv n τ)).symm
    (Matrix.SymmFrobenius.ofIsSymm (momentMatrix τ L) (momentMatrix_isSymm τ L))

@[simp] theorem toMatrix_homogMomentSymm_apply (n τ : ℕ) (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (α β : (Finset.univ : Finset (HomogExp n τ))) :
    (homogMomentSymm n τ L).toMatrix α β =
      L (MvPolynomial.monomial
        ((homogUnivBoundedEquiv n τ α).1 + (homogUnivBoundedEquiv n τ β).1) 1) := by
  have hY : symmFrobeniusCongr (homogUnivBoundedEquiv n τ) (homogMomentSymm n τ L) =
      Matrix.SymmFrobenius.ofIsSymm (momentMatrix τ L) (momentMatrix_isSymm τ L) :=
    (symmFrobeniusCongr (homogUnivBoundedEquiv n τ)).apply_symm_apply _
  have h := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hY)
    (homogUnivBoundedEquiv n τ α)) (homogUnivBoundedEquiv n τ β)
  rwa [toMatrix_symmFrobeniusCongr_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Matrix.SymmFrobenius.toMatrix_ofIsSymm, momentMatrix_apply] at h

/-- Every lifted moment matrix `homogMomentSymm n τ L` lies in
`consistencySubspace Finset.univ`. -/
theorem homogMomentSymm_mem_consistencySubspace (n τ : ℕ) (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) :
    homogMomentSymm n τ L ∈ consistencySubspace Finset.univ := by
  rw [mem_consistencySubspace_iff]; intro α β γ δ h
  rw [toMatrix_homogMomentSymm_apply, toMatrix_homogMomentSymm_apply]
  refine congrArg L (congrArg (fun m ↦ MvPolynomial.monomial m 1) (Finsupp.ext fun i ↦ ?_))
  simpa only [Finsupp.add_apply, homogUnivBoundedEquiv_apply_val] using DFunLike.congr_fun h i.succ

/-- Normalization entry `⟪normMatrix, homogMomentSymm n τ L⟫` equals `L 1`. -/
theorem inner_normMatrix_homogMomentSymm (n τ : ℕ) (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) :
    inner ℝ (normMatrix Finset.univ (Finset.mem_univ (leadExp n τ))) (homogMomentSymm n τ L) =
      L 1 := by
  rw [inner_normMatrix_eq_apply, toMatrix_homogMomentSymm_apply]
  have hz : (homogUnivBoundedEquiv n τ ⟨leadExp n τ, Finset.mem_univ _⟩).1 = 0 := by ext; simp
  rw [hz, add_zero, MvPolynomial.monomial_zero', map_one]

/-- `homogMomentSymm n τ L` is positive semidefinite iff `momentMatrix τ L` is positive
semidefinite. -/
theorem homogMomentSymm_mem_psdCone_iff (n τ : ℕ) (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) :
    homogMomentSymm n τ L ∈ ProperCone.psdCone _ ↔ (momentMatrix τ L).PosSemidef := by
  have hY : symmFrobeniusCongr (homogUnivBoundedEquiv n τ) (homogMomentSymm n τ L) =
      Matrix.SymmFrobenius.ofIsSymm (momentMatrix τ L) (momentMatrix_isSymm τ L) :=
    (symmFrobeniusCongr (homogUnivBoundedEquiv n τ)).apply_symm_apply _
  rw [← symmFrobeniusCongr_mem_psdCone_iff (homogUnivBoundedEquiv n τ), hY,
    ProperCone.mem_psdCone_iff, Matrix.SymmFrobenius.toMatrix_ofIsSymm]

/-- Round-trip identity: for `X ∈ consistencySubspace Finset.univ`,
`homogMomentSymm n τ (rieszMapOfConsistent X) = X`. -/
theorem homogMomentSymm_rieszMapOfConsistent {n τ : ℕ}
    {X : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ))}
    (hX : X ∈ consistencySubspace Finset.univ) :
    homogMomentSymm n τ (rieszMapOfConsistent X) = X := by
  ext α β; rw [toMatrix_homogMomentSymm_apply, ← momentMatrix_apply,
    momentMatrix_rieszMapOfConsistent hX]; simp

/-- Point evaluation of `rieszMapOfConsistent` on
`liftedMonomialMatrix Finset.univ (Fin.cons 1 w)` recovers `MvPolynomial.eval w p` for every
polynomial `p` of degree at most `2 * τ`. -/
theorem rieszMapOfConsistent_liftedMonomialMatrix_cons_one {n : ℕ} (τ : ℕ) (w : Fin n → ℝ)
    {p : MvPolynomial (Fin n) ℝ} (hp : p.totalDegree ≤ 2 * τ) :
    rieszMapOfConsistent (liftedMonomialMatrix (Finset.univ : Finset (HomogExp n τ))
      (Fin.cons 1 w)) p = MvPolynomial.eval w p := by
  have hmon : ∀ γ : BoundedDegreeIndex (Fin n) (2 * τ),
      rieszMapOfConsistent (liftedMonomialMatrix (Finset.univ : Finset (HomogExp n τ))
        (Fin.cons 1 w)) (MvPolynomial.monomial γ.1 1) =
          MvPolynomial.eval w (MvPolynomial.monomial γ.1 1) := fun γ ↦ by
    obtain ⟨α, β, hαβ⟩ := exists_boundedDegreeIndex_add_eq γ
    rw [rieszMapOfConsistent, truncatedRieszMap_monomial, consistentMomentSeq_eq_of_add
        (liftedMonomialMatrix_mem_consistencySubspace Finset.univ (Fin.cons 1 w)) hαβ,
      toMatrix_liftedMonomialMatrix_apply, homogUnivBoundedEquiv_symm_val,
      homogUnivBoundedEquiv_symm_val, ← evalExp_add, evalExp_def, Fin.prod_univ_succ,
      MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    simp [← hαβ, pow_add, Finset.prod_mul_distrib]
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun δ hδ ↦ ?_
  have hdeg : δ.degree ≤ 2 * τ := le_trans (MvPolynomial.le_totalDegree hδ) hp
  rw [show MvPolynomial.monomial δ (p.coeff δ) = p.coeff δ • MvPolynomial.monomial δ (1 : ℝ) by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, smul_eq_mul, hmon ⟨δ, hdeg⟩]
  simp [MvPolynomial.smul_eq_C_mul]

/-- Symmetric localizing matrix operator $\mathcal{M}_h(X) \in \mathbb{S}^{\tau - \tilde{d}_h}$
associated with `h : MvPolynomial (Fin n) ℝ` and `X` on `HomogExp n τ`. -/
noncomputable def momentLocalizingSymm {n τ : ℕ} (h : MvPolynomial (Fin n) ℝ)
    (X : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ))) :
    Matrix.SymmFrobenius (BoundedDegreeIndex (Fin n) (τ - polyHalfDegree h)) :=
  Matrix.SymmFrobenius.ofIsSymm
    (localizingMatrix (τ - polyHalfDegree h) h (rieszMapOfConsistent X))
    (localizingMatrix_isSymm _ h _)

theorem momentLocalizingSymm_def {n τ : ℕ} (h : MvPolynomial (Fin n) ℝ)
    (X : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ))) :
    momentLocalizingSymm h X =
      Matrix.SymmFrobenius.ofIsSymm
        (localizingMatrix (τ - polyHalfDegree h) h (rieszMapOfConsistent X))
        (localizingMatrix_isSymm _ h _) := by dsimp [momentLocalizingSymm]

@[simp] theorem toMatrix_momentLocalizingSymm_apply {n τ : ℕ} (h : MvPolynomial (Fin n) ℝ)
    (X : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ)))
    (β₁ β₂ : BoundedDegreeIndex (Fin n) (τ - polyHalfDegree h)) :
    (momentLocalizingSymm h X).toMatrix β₁ β₂ =
      rieszMapOfConsistent X (h * MvPolynomial.monomial (β₁.1 + β₂.1) 1) := by
  rw [momentLocalizingSymm_def, Matrix.SymmFrobenius.toMatrix_ofIsSymm, localizingMatrix_apply]

/-- When `polyHalfDegree h ≤ τ` and `0 ≤ eval w h`, the localizing matrix of
`liftedMonomialMatrix Finset.univ (Fin.cons 1 w)` lies in `psdCone`. -/
theorem momentLocalizingSymm_liftedMonomialMatrix_mem_psdCone {n : ℕ} (τ : ℕ)
    {h : MvPolynomial (Fin n) ℝ} (hdeg : polyHalfDegree h ≤ τ)
    {w : Fin n → ℝ} (hw : 0 ≤ MvPolynomial.eval w h) :
    momentLocalizingSymm h
      (liftedMonomialMatrix (Finset.univ : Finset (HomogExp n τ)) (Fin.cons 1 w)) ∈
        ProperCone.psdCone _ := by
  rw [ProperCone.mem_psdCone_iff]
  have heq : (momentLocalizingSymm h
        (liftedMonomialMatrix (Finset.univ : Finset (HomogExp n τ)) (Fin.cons 1 w))).toMatrix =
      localizingMatrix (τ - polyHalfDegree h) h (MvPolynomial.aeval w).toLinearMap := by
    ext β₁ β₂; rw [toMatrix_momentLocalizingSymm_apply, localizingMatrix_apply]
    have hpdeg : (h * MvPolynomial.monomial (β₁.1 + β₂.1) (1 : ℝ)).totalDegree ≤ 2 * τ := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hh := totalDegree_le_two_mul_polyHalfDegree h
      have hm : (MvPolynomial.monomial (β₁.1 + β₂.1) (1 : ℝ)).totalDegree ≤
          (β₁.1 + β₂.1).degree := MvPolynomial.totalDegree_monomial_le _ _
      have hb : (β₁.1 + β₂.1).degree ≤ 2 * (τ - polyHalfDegree h) := by
        rw [map_add]; have := β₁.2; have := β₂.2; omega
      omega
    rw [rieszMapOfConsistent_liftedMonomialMatrix_cons_one τ w hpdeg]; rfl
  rw [heq]; exact posSemidef_localizingMatrix_eval_of_nonneg _ hw

/-! #### Subsection 2.2.1: Equality-Constrained Problem and Redundant Monomial Multipliers -/

/-- Index type of redundant monomial-multiplied equality constraints
$g_i(w) w^\beta = 0$ for $|\beta| \le 2\tau - \deg g_i$. -/
abbrev RedundantEqIndex {n l : ℕ} (τ : ℕ) (g : Fin l → MvPolynomial (Fin n) ℝ) : Type :=
  Σ i : Fin l, BoundedDegreeIndex (Fin n) (2 * τ - (g i).totalDegree)

/-- Number of redundant monomial-multiplied equality constraints. -/
noncomputable def redundantEqCard {n l : ℕ} (τ : ℕ) (g : Fin l → MvPolynomial (Fin n) ℝ) : ℕ :=
  Fintype.card (RedundantEqIndex τ g)

/-- `Fin`-indexed family of redundant equality polynomials $f_{i, \beta}(w) = g_i(w) w^\beta$. -/
noncomputable def redundantEqFamily {n l : ℕ} (τ : ℕ) (g : Fin l → MvPolynomial (Fin n) ℝ) :
    Fin (redundantEqCard τ g) → MvPolynomial (Fin n) ℝ := fun k ↦
  let p := (Fintype.equivFin (RedundantEqIndex τ g)).symm k
  g p.1 * MvPolynomial.monomial p.2.1 1

/-- Adjoining redundant monomial-multiplied equalities preserves `popFeasibleSet` on any domain
`D`. -/
@[simp] theorem popFeasibleSet_redundantEqFamily {n l : ℕ} (τ : ℕ) (D : Set (Fin n → ℝ))
    (g : Fin l → MvPolynomial (Fin n) ℝ) :
    popFeasibleSet D (redundantEqFamily τ g) = popFeasibleSet D g := by
  ext w; rw [mem_popFeasibleSet_iff, mem_popFeasibleSet_iff]
  refine ⟨fun ⟨hwD, hall⟩ ↦ ⟨hwD, fun i ↦ ?_⟩, fun ⟨hwD, hall⟩ ↦ ⟨hwD, fun k ↦ ?_⟩⟩
  · have hk := hall (Fintype.equivFin (RedundantEqIndex τ g) ⟨i, ⟨0, by simp⟩⟩)
    dsimp [redundantEqFamily] at hk; rw [Equiv.symm_apply_apply] at hk; simpa using hk
  · dsimp [redundantEqFamily]; rw [map_mul, hall _, zero_mul]

/-- Adjoining redundant monomial-multiplied equalities preserves `popOptVal` on any domain `D`. -/
@[simp] theorem popOptVal_redundantEqFamily {n l : ℕ} (τ : ℕ) (D : Set (Fin n → ℝ))
    (f₀ : MvPolynomial (Fin n) ℝ) (g : Fin l → MvPolynomial (Fin n) ℝ) :
    popOptVal D f₀ (redundantEqFamily τ g) = popOptVal D f₀ g := by
  rw [popOptVal_def, popOptVal_def, popFeasibleSet_redundantEqFamily]

/-- Total degree of every redundant equality polynomial `redundantEqFamily τ g k` is at most
`2 * τ` when each `(g i).totalDegree ≤ 2 * τ`. -/
theorem totalDegree_redundantEqFamily_le {n l : ℕ} (τ : ℕ)
    {g : Fin l → MvPolynomial (Fin n) ℝ} (hg : ∀ i, (g i).totalDegree ≤ 2 * τ)
    (k : Fin (redundantEqCard τ g)) :
    (redundantEqFamily τ g k).totalDegree ≤ 2 * τ := by
  dsimp [redundantEqFamily]
  set p := (Fintype.equivFin (RedundantEqIndex τ g)).symm k
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hm : (MvPolynomial.monomial p.2.1 (1 : ℝ)).totalDegree ≤ p.2.1.degree :=
    MvPolynomial.totalDegree_monomial_le _ _
  have hp2 := p.2.2
  have hgi := hg p.1
  omega

/-- Every polynomial `f₀` and redundant constraint `redundantEqFamily τ g k` of degree at most
`2 * τ` admits a symmetric matrix representation `Q0` and `Q k` on `Finset.univ`. -/
theorem exists_redundantEq_symmFrobenius_rep {n l : ℕ} (τ : ℕ)
    {f₀ : MvPolynomial (Fin n) ℝ} {g : Fin l → MvPolynomial (Fin n) ℝ}
    (hf₀ : f₀.totalDegree ≤ 2 * τ) (hg : ∀ i, (g i).totalDegree ≤ 2 * τ) :
    (∃ Q0 : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ)),
      ∀ x, MvPolynomial.eval x (homogenizePoly (2 * τ) f₀) =
        inner ℝ Q0 (liftedMonomialMatrix Finset.univ x)) ∧
    (∃ Q : Fin (redundantEqCard τ g) →
        Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ)),
      ∀ k x, MvPolynomial.eval x (homogenizePoly (2 * τ) (redundantEqFamily τ g k)) =
        inner ℝ (Q k) (liftedMonomialMatrix Finset.univ x)) :=
  ⟨exists_symmFrobenius_rep_of_totalDegree_le hf₀,
    ⟨fun k ↦ (exists_symmFrobenius_rep_of_totalDegree_le
        (totalDegree_redundantEqFamily_le τ hg k)).choose,
     fun k ↦ (exists_symmFrobenius_rep_of_totalDegree_le
        (totalDegree_redundantEqFamily_le τ hg k)).choose_spec⟩⟩

/-- Feasible set of the equality-constrained moment relaxation `(SOS_e)`. -/
def sosEqFeasibleSet {n τ m : ℕ} (𝒜 : Finset (HomogExp n τ)) (he : leadExp n τ ∈ 𝒜)
    (Q : Fin m → Matrix.SymmFrobenius 𝒜) : Set (Matrix.SymmFrobenius 𝒜) :=
  {X | inner ℝ (normMatrix 𝒜 he) X = 1 ∧ (∀ i, inner ℝ (Q i) X = 0) ∧
    X ∈ ProperCone.psdCone 𝒜 ∧ X ∈ consistencySubspace 𝒜}

/-- Optimal value of the equality-constrained moment relaxation `(SOS_e)`. -/
noncomputable def sosEqOptVal {n τ m : ℕ} (𝒜 : Finset (HomogExp n τ)) (he : leadExp n τ ∈ 𝒜)
    (Q0 : Matrix.SymmFrobenius 𝒜) (Q : Fin m → Matrix.SymmFrobenius 𝒜) : EReal :=
  infObjVal (fun X ↦ inner ℝ Q0 X) (sosEqFeasibleSet 𝒜 he Q)

/-- `(SOS_e)` coincides identically with the polyhedral-SDP relaxation `(SDP_e^R)`
(`Pcone = univ`, `A = 0`). -/
theorem sosEqOptVal_eq_polySdpOptVal {n τ m : ℕ} (𝒜 : Finset (HomogExp n τ))
    (he : leadExp n τ ∈ 𝒜) (Q0 : Matrix.SymmFrobenius 𝒜)
    (Q : Fin m → Matrix.SymmFrobenius 𝒜) :
    sosEqOptVal 𝒜 he Q0 Q =
      polySdpOptVal 𝒜 he Set.univ (0 : Matrix (Fin 0) 𝒜 ℝ) Q0 Q := by
  rw [polySdpOptVal_def]; dsimp [sosEqOptVal]; congr 1
  ext X; rw [mem_polySdpFeasibleSet_iff]; dsimp [sosEqFeasibleSet]; simp

/-- `(SOS_e)` (= `(SDP_e^R)`) constructed from `redundantEqFamily τ g` lower-bounds `(POP_e)`. -/
theorem sosEqOptVal_le_popOptVal {n l : ℕ} (τ : ℕ)
    {f₀ : MvPolynomial (Fin n) ℝ} {g : Fin l → MvPolynomial (Fin n) ℝ}
    {Q0 : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ))}
    {Q : Fin (redundantEqCard τ g) →
      Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ))}
    (hQ0 : ∀ x, MvPolynomial.eval x (homogenizePoly (2 * τ) f₀) =
      inner ℝ Q0 (liftedMonomialMatrix Finset.univ x))
    (hQ : ∀ k x, MvPolynomial.eval x (homogenizePoly (2 * τ) (redundantEqFamily τ g k)) =
      inner ℝ (Q k) (liftedMonomialMatrix Finset.univ x)) :
    sosEqOptVal (Finset.univ : Finset (HomogExp n τ))
        (Finset.mem_univ (leadExp n τ)) Q0 Q ≤
      popOptVal Set.univ f₀ g := by
  rw [sosEqOptVal_eq_polySdpOptVal, ← popOptVal_redundantEqFamily τ Set.univ f₀ g]
  exact sdpOptVal_le_popOptVal (Finset.mem_univ (leadExp n τ)) hQ0 hQ
    (fun _ _ ↦ Matrix.ext fun i _ ↦ Fin.elim0 i)

/-! #### Subsection 2.2.2: Nonnegativity-Constrained Problem and Order-One Tightness -/

/-- Hadamard squared-variable polynomial substitution $p(s \circ s)$. -/
noncomputable def sqSubstPoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.eval₂ MvPolynomial.C (fun i ↦ MvPolynomial.X i ^ 2) p

@[simp] theorem eval_sqSubstPoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (s : Fin n → ℝ) :
    MvPolynomial.eval s (sqSubstPoly p) = MvPolynomial.eval (fun i ↦ s i ^ 2) p := by
  dsimp [sqSubstPoly]; rw [MvPolynomial.eval_eval₂]
  have hC : (MvPolynomial.eval s).comp MvPolynomial.C = RingHom.id ℝ := by ext r; simp
  rw [hC]; congr 1; ext i; simp

private theorem sqSubstPoly_monomial {n : ℕ} (α : Fin n →₀ ℕ) (r : ℝ) :
    sqSubstPoly (MvPolynomial.monomial α r) = MvPolynomial.monomial (2 • α) r := by
  dsimp [sqSubstPoly]
  rw [MvPolynomial.eval₂_monomial, MvPolynomial.monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [← pow_mul]

private theorem homogenizePoly_monomial {n : ℕ} (d : ℕ) (α : Fin n →₀ ℕ) (r : ℝ) :
    homogenizePoly d (MvPolynomial.monomial α r) =
      MvPolynomial.monomial (liftHomogExp d α) r := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [homogenizePoly_def, MvPolynomial.support_monomial,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hr h)), Finset.sum_singleton,
      MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]

private theorem homogenizePoly_sum {n : ℕ} {ι : Type*} (d : ℕ) (s : Finset ι)
    (g : ι → MvPolynomial (Fin n) ℝ) :
    homogenizePoly d (∑ i ∈ s, g i) = ∑ i ∈ s, homogenizePoly d (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, homogenizePoly_add, ih, Finset.sum_insert ha]

private theorem liftHomogExp_two_nsmul {n d : ℕ} {α : Fin n →₀ ℕ}
    (hα : (α.sum fun _ k ↦ k) ≤ d) :
    liftHomogExp (2 * d) (2 • α) = 2 • liftHomogExp d α := by
  ext j; refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp only [liftHomogExp_zero, Finsupp.smul_apply, smul_eq_mul]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp only [Finsupp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hα; omega
  · simp only [liftHomogExp_succ, Finsupp.smul_apply, smul_eq_mul]

/-- Homogenizing `sqSubstPoly p` to degree `4τ` and evaluating at `s` equals evaluating the
`2τ`-homogenization of `p` at the componentwise squares `(s j ^ 2)`. -/
theorem eval_homogenizePoly_sqSubstPoly {n τ : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ 2 * τ) (s : Fin (n + 1) → ℝ) :
    MvPolynomial.eval s (homogenizePoly (2 * (2 * τ)) (sqSubstPoly p)) =
      MvPolynomial.eval (fun j ↦ s j ^ 2) (homogenizePoly (2 * τ) p) := by
  have hsq : sqSubstPoly p = ∑ α ∈ p.support, MvPolynomial.monomial (2 • α) (p.coeff α) := by
    conv_lhs => rw [p.as_sum]
    dsimp [sqSubstPoly]; rw [MvPolynomial.eval₂_sum]
    exact Finset.sum_congr rfl fun α _ ↦ sqSubstPoly_monomial α (p.coeff α)
  rw [hsq, homogenizePoly_sum, homogenizePoly_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hdeg : (α.sum fun _ k ↦ k) ≤ 2 * τ := by
    simpa only [Finsupp.degree_eq_sum] using le_trans (MvPolynomial.le_totalDegree hα) hp
  rw [homogenizePoly_monomial, liftHomogExp_two_nsmul hdeg,
    MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Finsupp.smul_apply, smul_eq_mul, pow_mul]

/-- Optimal-value equivalence between the squared-variable unconstrained POP `(POP_n^{sq})` and
the nonnegativity-constrained POP `(POP_n)` / `(POP_n^R)`. -/
theorem popOptVal_sqSubstPoly {n m : ℕ} (f₀ : MvPolynomial (Fin n) ℝ)
    (f : Fin m → MvPolynomial (Fin n) ℝ) :
    popOptVal Set.univ (sqSubstPoly f₀) (fun i ↦ sqSubstPoly (f i)) =
      popOptVal (nonnegOrthantSet (Fin n)) f₀ f := by
  rw [popOptVal_def, popOptVal_def, infObjVal_def, infObjVal_def]; congr 1; ext v
  refine ⟨fun ⟨s, hs, hv⟩ ↦ ?_, fun ⟨w, hw, hv⟩ ↦ ?_⟩
  · rw [mem_popFeasibleSet_iff] at hs
    refine ⟨fun i ↦ s i ^ 2, mem_popFeasibleSet_iff.mpr
      ⟨mem_nonnegOrthantSet_iff.mpr fun i ↦ sq_nonneg (s i), fun i ↦ ?_⟩,
      by dsimp only at hv ⊢; rwa [eval_sqSubstPoly] at hv⟩
    simpa only [eval_sqSubstPoly] using hs.2 i
  · rw [mem_popFeasibleSet_iff, mem_nonnegOrthantSet_iff] at hw
    have hsq : (fun i ↦ (√(w i)) ^ 2) = w := funext fun i ↦ Real.sq_sqrt (hw.1 i)
    exact ⟨fun i ↦ √(w i), mem_popFeasibleSet_iff.mpr ⟨Set.mem_univ _, fun i ↦ by
      rw [eval_sqSubstPoly, hsq, hw.2 i]⟩, by dsimp only at hv ⊢; rwa [eval_sqSubstPoly, hsq]⟩

/-- Doubles every coordinate of `α : HomogExp n τ` to obtain $2\alpha \in \mathcal{A}_{2\tau}$. -/
noncomputable def doubleHomogExp {n τ : ℕ} (α : HomogExp n τ) : HomogExp n (2 * τ) :=
  ⟨2 • α.1, by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    have h := α.2; rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h
    rw [show ∑ j : Fin (n + 1), (2 • α.1) j = 2 * ∑ j : Fin (n + 1), α.1 j from
      (Finset.mul_sum _ _ _).symm, h]⟩

private theorem doubleHomogExp_apply {n τ : ℕ} (α : HomogExp n τ) (j : Fin (n + 1)) :
    (doubleHomogExp α).1 j = 2 * α.1 j := by dsimp [doubleHomogExp]

theorem doubleHomogExp_injective (n τ : ℕ) :
    Function.Injective (doubleHomogExp (n := n) (τ := τ)) := fun α β h ↦ Subtype.ext <|
  Finsupp.ext fun j ↦ by
    have hj := DFunLike.congr_fun (congrArg Subtype.val h) j
    rw [doubleHomogExp_apply, doubleHomogExp_apply] at hj; omega

@[simp] theorem doubleHomogExp_leadExp (n τ : ℕ) :
    doubleHomogExp (leadExp n τ) = leadExp n (2 * τ) := by
  apply Subtype.ext; ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;>
    simp [doubleHomogExp_apply, leadExp_def]

/-- Doubled exponent index set $2 \mathcal{A} \subseteq \mathcal{A}_{2\tau}$. -/
noncomputable def doubleHomogExpSet {n τ : ℕ} (𝒜 : Finset (HomogExp n τ)) :
    Finset (HomogExp n (2 * τ)) := 𝒜.image doubleHomogExp

theorem leadExp_mem_doubleHomogExpSet {n τ : ℕ} {𝒜 : Finset (HomogExp n τ)}
    (he : leadExp n τ ∈ 𝒜) : leadExp n (2 * τ) ∈ doubleHomogExpSet 𝒜 :=
  doubleHomogExp_leadExp n τ ▸ Finset.mem_image_of_mem _ he

/-- Canonical bijection $\mathcal{A} \simeq 2 \mathcal{A}$. -/
noncomputable def doubleExpEquiv {n τ : ℕ} (𝒜 : Finset (HomogExp n τ)) :
    𝒜 ≃ doubleHomogExpSet 𝒜 := by
  classical
  refine Equiv.ofBijective (fun α ↦ ⟨doubleHomogExp α.1, Finset.mem_image_of_mem _ α.2⟩) ⟨?_, ?_⟩
  · intro _ _ h; exact Subtype.ext (doubleHomogExp_injective n τ (congrArg Subtype.val h))
  · rintro ⟨_, hγ⟩; obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hγ; exact ⟨⟨α, hα⟩, rfl⟩

@[simp] private theorem doubleExpEquiv_val {n τ : ℕ} (𝒜 : Finset (HomogExp n τ)) (α : 𝒜) :
    (doubleExpEquiv 𝒜 α).1 = doubleHomogExp α.1 := rfl

/-- Isometric linear equivalence $\mathbb{S}^{\mathcal{A}} \simeq_{\ell_2}
\mathbb{S}^{2\mathcal{A}}$ induced by `doubleExpEquiv`. -/
noncomputable def doubleSymmEquiv {n τ : ℕ} (𝒜 : Finset (HomogExp n τ)) :
    Matrix.SymmFrobenius 𝒜 ≃ₗᵢ[ℝ] Matrix.SymmFrobenius (doubleHomogExpSet 𝒜) :=
  symmFrobeniusCongr (doubleExpEquiv 𝒜)

/-- Lifted monomial matrix on `doubleHomogExpSet 𝒜` at `s` equals the `doubleSymmEquiv` image
of the lifted monomial matrix on `𝒜` at the componentwise squares `(fun j ↦ s j ^ 2)`. -/
theorem liftedMonomialMatrix_doubleHomogExpSet {n τ : ℕ} (𝒜 : Finset (HomogExp n τ))
    (s : Fin (n + 1) → ℝ) :
    liftedMonomialMatrix (doubleHomogExpSet 𝒜) s =
      doubleSymmEquiv 𝒜 (liftedMonomialMatrix 𝒜 (fun j ↦ s j ^ 2)) := by
  ext u v
  obtain ⟨α, rfl⟩ := (doubleExpEquiv 𝒜).surjective u
  obtain ⟨β, rfl⟩ := (doubleExpEquiv 𝒜).surjective v
  have hev : ∀ γ : HomogExp n τ,
      evalExp s (doubleHomogExp γ).1 = evalExp (fun j ↦ s j ^ 2) γ.1 := fun γ ↦ by
    simp only [evalExp_def, doubleHomogExp_apply, pow_mul]
  rw [toMatrix_liftedMonomialMatrix_apply, doubleSymmEquiv, toMatrix_symmFrobeniusCongr_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, toMatrix_liftedMonomialMatrix_apply,
    doubleExpEquiv_val, doubleExpEquiv_val, hev, hev]

/-- Symmetric representation identity for `sqSubstPoly p` against
`liftedMonomialMatrix (doubleHomogExpSet 𝒜) s`. -/
theorem inner_doubleSymmEquiv_liftedMonomialMatrix {n τ : ℕ} {𝒜 : Finset (HomogExp n τ)}
    {p : MvPolynomial (Fin n) ℝ} (hp : p.totalDegree ≤ 2 * τ)
    {Q : Matrix.SymmFrobenius 𝒜}
    (hQ : ∀ x, MvPolynomial.eval x (homogenizePoly (2 * τ) p) =
      inner ℝ Q (liftedMonomialMatrix 𝒜 x))
    (s : Fin (n + 1) → ℝ) :
    MvPolynomial.eval s (homogenizePoly (2 * (2 * τ)) (sqSubstPoly p)) =
      inner ℝ (doubleSymmEquiv 𝒜 Q) (liftedMonomialMatrix (doubleHomogExpSet 𝒜) s) := by
  rw [eval_homogenizePoly_sqSubstPoly hp, hQ (fun j ↦ s j ^ 2),
    liftedMonomialMatrix_doubleHomogExpSet, (doubleSymmEquiv 𝒜).inner_map_map]

/-- Polyhedral-SDP relaxation on $2\mathcal{A}$ with `nonnegSymmCone` coincides identically with
`(SDP_n^R)` on $\mathcal{A}$. -/
theorem polySdpOptVal_doubleHomogExpSet {n τ l : ℕ} {𝒜 : Finset (HomogExp n τ)}
    (he : leadExp n τ ∈ 𝒜) (Q0 : Matrix.SymmFrobenius 𝒜)
    (Q : Fin l → Matrix.SymmFrobenius 𝒜) :
    polySdpOptVal (doubleHomogExpSet 𝒜) (leadExp_mem_doubleHomogExpSet he)
        (nonnegSymmCone (doubleHomogExpSet 𝒜)) (0 : Matrix (Fin 0) (doubleHomogExpSet 𝒜) ℝ)
        (doubleSymmEquiv 𝒜 Q0) (fun i ↦ doubleSymmEquiv 𝒜 (Q i)) =
      polySdpOptVal 𝒜 he (nonnegSymmCone 𝒜) (0 : Matrix (Fin 0) 𝒜 ℝ) Q0 Q := by
  symm; refine polySdpOptVal_congr (doubleExpEquiv 𝒜)
    (symmFrobeniusCongr_normMatrix (doubleExpEquiv 𝒜) (Subtype.ext (doubleHomogExp_leadExp n τ)))
    (symmFrobeniusCongr_consistencySubspace_iff (doubleExpEquiv 𝒜) fun a b c d ↦ ?_)
    (fun X ↦ ?_) (fun X ↦ by constructor <;> intro _ <;> exact Matrix.ext fun i _ ↦ Fin.elim0 i)
    Q0 Q
  · refine ⟨fun h ↦ Finsupp.ext fun j ↦ ?_, fun h ↦ Finsupp.ext fun j ↦ ?_⟩ <;>
      have hj := DFunLike.congr_fun h j <;>
      simp only [Finsupp.add_apply, doubleExpEquiv_val, doubleHomogExp_apply] at hj ⊢ <;> omega
  · simp only [SetLike.mem_coe, mem_nonnegSymmCone_iff]
    refine ⟨fun h a b ↦ ?_, fun h u v ↦ ?_⟩
    · have h' := h (doubleExpEquiv 𝒜 a) (doubleExpEquiv 𝒜 b)
      rwa [toMatrix_symmFrobeniusCongr_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h'
    · rw [toMatrix_symmFrobeniusCongr_apply]; exact h _ _

/-- Combined Figure 2c relaxation equivalence and lower-bound chain linking `(SDP_n^R)` on
$\mathcal{A}$, the squared-variable relaxation `(SDP_n^{sq})` on $2\mathcal{A}$, `(POP_n^{sq})`,
and `(POP_n)`. -/
theorem polySdpOptVal_doubleHomogExpSet_le_popOptVal {n τ l : ℕ} {𝒜 : Finset (HomogExp n τ)}
    (he : leadExp n τ ∈ 𝒜) {f₀ : MvPolynomial (Fin n) ℝ} {g : Fin l → MvPolynomial (Fin n) ℝ}
    (hf₀ : f₀.totalDegree ≤ 2 * τ) (hg : ∀ i, (g i).totalDegree ≤ 2 * τ)
    {Q0 : Matrix.SymmFrobenius 𝒜} {Q : Fin l → Matrix.SymmFrobenius 𝒜}
    (hQ0 : ∀ x, MvPolynomial.eval x (homogenizePoly (2 * τ) f₀) =
      inner ℝ Q0 (liftedMonomialMatrix 𝒜 x))
    (hQ : ∀ i x, MvPolynomial.eval x (homogenizePoly (2 * τ) (g i)) =
      inner ℝ (Q i) (liftedMonomialMatrix 𝒜 x)) :
    polySdpOptVal (doubleHomogExpSet 𝒜) (leadExp_mem_doubleHomogExpSet he)
        (nonnegSymmCone (doubleHomogExpSet 𝒜)) (0 : Matrix (Fin 0) (doubleHomogExpSet 𝒜) ℝ)
        (doubleSymmEquiv 𝒜 Q0) (fun i ↦ doubleSymmEquiv 𝒜 (Q i)) =
      polySdpOptVal 𝒜 he (nonnegSymmCone 𝒜) (0 : Matrix (Fin 0) 𝒜 ℝ) Q0 Q ∧
    polySdpOptVal (doubleHomogExpSet 𝒜) (leadExp_mem_doubleHomogExpSet he)
        (nonnegSymmCone (doubleHomogExpSet 𝒜)) (0 : Matrix (Fin 0) (doubleHomogExpSet 𝒜) ℝ)
        (doubleSymmEquiv 𝒜 Q0) (fun i ↦ doubleSymmEquiv 𝒜 (Q i)) ≤
      popOptVal Set.univ (sqSubstPoly f₀) (fun i ↦ sqSubstPoly (g i)) ∧
    popOptVal Set.univ (sqSubstPoly f₀) (fun i ↦ sqSubstPoly (g i)) =
      popOptVal (nonnegOrthantSet (Fin n)) f₀ g := by
  refine ⟨polySdpOptVal_doubleHomogExpSet he Q0 Q, ?_, popOptVal_sqSubstPoly f₀ g⟩
  refine polySdpOptVal_le_popOptVal (leadExp_mem_doubleHomogExpSet he)
    (inner_doubleSymmEquiv_liftedMonomialMatrix hf₀ hQ0)
    (fun i ↦ inner_doubleSymmEquiv_liftedMonomialMatrix (hg i) (hQ i))
    (fun s _ ↦ ?_) (fun _ _ ↦ Matrix.ext fun i _ ↦ Fin.elim0 i)
  rw [liftedMonomialMatrix_doubleHomogExpSet]
  refine SetLike.mem_coe.mpr (mem_nonnegSymmCone_iff.mpr fun u v ↦ ?_)
  rw [doubleSymmEquiv, toMatrix_symmFrobeniusCongr_apply]
  exact mem_nonnegSymmCone_iff.mp (liftedMonomialMatrix_mem_nonnegSymmCone 𝒜
    (mem_nonnegOrthantSet_iff.mpr fun j ↦ sq_nonneg _)) _ _

/-- Feasible set of the moment-SOS relaxation `(SOS_n)` for nonnegativity-constrained POPs. -/
def sosNonnegFeasibleSet {n m : ℕ} (τ : ℕ)
    (Q : Fin m → Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ))) :
    Set (Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ))) :=
  {X | inner ℝ (normMatrix Finset.univ (Finset.mem_univ (leadExp n τ))) X = 1 ∧
    (∀ i : Fin m, inner ℝ (Q i) X = 0) ∧
    (∀ j : Fin n, momentLocalizingSymm (MvPolynomial.X j) X ∈ ProperCone.psdCone _) ∧
    X ∈ ProperCone.psdCone _ ∧ X ∈ consistencySubspace Finset.univ}

/-- Optimal value of the moment-SOS relaxation `(SOS_n)` for nonnegativity-constrained POPs. -/
noncomputable def sosNonnegOptVal {n m : ℕ} (τ : ℕ)
    (Q0 : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ)))
    (Q : Fin m → Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n τ))) : EReal :=
  infObjVal (fun X ↦ inner ℝ Q0 X) (sosNonnegFeasibleSet τ Q)

/-- At order `τ = 1`, every feasible matrix of `(SDP_n^R)` is feasible for `(SOS_n)`. -/
theorem sdpNonnegFeasible_subset_sosNonnegFeasible_one {n m : ℕ}
    (Q : Fin m → Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n 1))) :
    polySdpFeasibleSet (Finset.univ : Finset (HomogExp n 1))
        (Finset.mem_univ (leadExp n 1))
        (nonnegSymmCone (Finset.univ : Finset (HomogExp n 1)))
        (0 : Matrix (Fin 0) _ ℝ) Q ⊆
      sosNonnegFeasibleSet 1 Q := by
  intro X hX; rw [mem_polySdpFeasibleSet_iff] at hX
  refine ⟨hX.1, hX.2.2.1, fun j ↦ ?_, hX.2.2.2.1, hX.2.2.2.2.2⟩
  have hdegX : polyHalfDegree (MvPolynomial.X j : MvPolynomial (Fin n) ℝ) = 1 := by
    rw [polyHalfDegree_def, MvPolynomial.totalDegree_X]
  let d := 1 - polyHalfDegree (MvPolynomial.X j : MvPolynomial (Fin n) ℝ)
  have hsub : ∀ β : BoundedDegreeIndex (Fin n) d, β.1 = 0 := fun β ↦
    eq_zero_of_finsupp_degree_eq_zero (Nat.eq_zero_of_le_zero ((show d = 0 by omega) ▸ β.2))
  have hentry : ∀ β₁ β₂ : BoundedDegreeIndex (Fin n) d,
      0 ≤ (momentLocalizingSymm (MvPolynomial.X j) X).toMatrix β₁ β₂ := fun β₁ β₂ ↦ by
    rw [toMatrix_momentLocalizingSymm_apply, hsub β₁, hsub β₂, add_zero,
      MvPolynomial.monomial_zero', map_one, mul_one,
      show (MvPolynomial.X j : MvPolynomial (Fin n) ℝ) =
        MvPolynomial.monomial (Finsupp.single j 1) 1 from rfl,
      rieszMapOfConsistent, truncatedRieszMap_monomial 1 _ ⟨Finsupp.single j 1, by simp⟩,
      consistentMomentSeq]
    exact mem_nonnegSymmCone_iff.mp hX.2.2.2.2.1 _ _
  rw [ProperCone.mem_psdCone_iff, Matrix.SymmFrobenius.posSemidef_toMatrix_iff]
  intro v; let β₀ : BoundedDegreeIndex (Fin n) d := ⟨0, by simp⟩
  have huniv : (Finset.univ : Finset (BoundedDegreeIndex (Fin n) d)) = {β₀} := by
    ext a; simp [Subtype.ext ((hsub a).trans (hsub β₀).symm)]
  simp only [PiLp.inner_apply, Matrix.mulVec, dotProduct, huniv, Finset.sum_singleton,
    RCLike.inner_apply, conj_trivial]
  nlinarith [hentry β₀ β₀, sq_nonneg (v.ofLp β₀)]

/-- At order `τ = 1`, `(SDP_n^R)` is at least as tight as the first-order moment-SOS relaxation
`(SOS_n)`. -/
theorem sosNonnegOptVal_one_le_sdpNonnegOptVal_one {n m : ℕ}
    (Q0 : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n 1)))
    (Q : Fin m → Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp n 1))) :
    sosNonnegOptVal 1 Q0 Q ≤
      polySdpOptVal (Finset.univ : Finset (HomogExp n 1)) (Finset.mem_univ (leadExp n 1))
        (nonnegSymmCone (Finset.univ : Finset (HomogExp n 1)))
        (0 : Matrix (Fin 0) _ ℝ) Q0 Q := by
  rw [polySdpOptVal_def]; dsimp [sosNonnegOptVal]
  exact infObjVal_anti _ (sdpNonnegFeasible_subset_sosNonnegFeasible_one Q)

/-- Explicit `n = 2, m = 1, τ = 1` witness (`f₀(w) = w₁ w₂`, `g₁(w) = 1 - w₁² - w₂²`) showing that
`(SDP_n^R)` can be strictly tighter than the first-order moment-SOS relaxation `(SOS_n)`:
`-1/2 = sosNonnegOptVal 1 Q0 ![Q1] < polySdpOptVal ... = 0` (`Figure 2c`, `main.tex:903-904`). -/
theorem exists_sosNonnegOptVal_one_lt_sdpNonnegOptVal_one :
    ∃ (Q0 Q1 : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp 2 1))),
      ⊥ < sosNonnegOptVal 1 Q0 ![Q1] ∧
      sosNonnegOptVal 1 Q0 ![Q1] = ((-1 / 2 : ℝ) : EReal) ∧
      polySdpOptVal (Finset.univ : Finset (HomogExp 2 1)) (Finset.mem_univ (leadExp 2 1))
        (nonnegSymmCone (Finset.univ : Finset (HomogExp 2 1)))
        (0 : Matrix (Fin 0) _ ℝ) Q0 ![Q1] = (0 : EReal) ∧
      sosNonnegOptVal 1 Q0 ![Q1] <
        polySdpOptVal (Finset.univ : Finset (HomogExp 2 1)) (Finset.mem_univ (leadExp 2 1))
          (nonnegSymmCone (Finset.univ : Finset (HomogExp 2 1)))
          (0 : Matrix (Fin 0) _ ℝ) Q0 ![Q1] ∧
      polySdpOptVal (Finset.univ : Finset (HomogExp 2 1)) (Finset.mem_univ (leadExp 2 1))
          (nonnegSymmCone (Finset.univ : Finset (HomogExp 2 1)))
          (0 : Matrix (Fin 0) _ ℝ) Q0 ![Q1] < ⊤ := by
  classical
  let e : Fin 3 → (Finset.univ : Finset (HomogExp 2 1)) := fun i ↦
    ⟨homogExpOneEquiv 2 i, Finset.mem_univ _⟩
  have he_inj : Function.Injective e := fun i j h ↦
    (homogExpOneEquiv 2).injective (congrArg Subtype.val h)
  have he0 : e 0 = ⟨leadExp 2 1, Finset.mem_univ _⟩ := Subtype.ext (homogExpOneEquiv_zero 2)
  let Q0 : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp 2 1)) :=
    (1 / 2 : ℝ) • Matrix.SymmFrobenius.symmSingle (e 1) (e 2)
  let Q1 : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp 2 1)) :=
    normMatrix Finset.univ (Finset.mem_univ (leadExp 2 1)) -
      Matrix.SymmFrobenius.symmSingle (e 1) (e 1) -
      Matrix.SymmFrobenius.symmSingle (e 2) (e 2)
  have hQ0_inner : ∀ X, inner ℝ Q0 X = X.toMatrix (e 1) (e 2) := fun X ↦ by
    rw [real_inner_smul_left,
      Matrix.SymmFrobenius.inner_symmSingle_left_of_ne (he_inj.ne (by decide))]
    ring
  have hQ1_inner : ∀ X, inner ℝ Q1 X =
      X.toMatrix (e 0) (e 0) - X.toMatrix (e 1) (e 1) - X.toMatrix (e 2) (e 2) := fun X ↦ by
    dsimp [Q1]; rw [inner_sub_left, inner_sub_left, inner_normMatrix_eq_apply, ← he0,
      Matrix.SymmFrobenius.inner_symmSingle_self_left,
      Matrix.SymmFrobenius.inner_symmSingle_self_left]
  let vStar : EuclideanSpace ℝ (Finset.univ : Finset (HomogExp 2 1)) :=
    WithLp.toLp 2 fun α ↦ if α = e 1 then 1 / √2 else if α = e 2 then -(1 / √2) else 0
  let XStar : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp 2 1)) :=
    normMatrix Finset.univ (Finset.mem_univ (leadExp 2 1)) +
      Matrix.SymmFrobenius.outerSelf vStar
  have hXStar_apply : ∀ a b, XStar.toMatrix (e a) (e b) =
      (if a = 0 ∧ b = 0 then (1 : ℝ) else 0) +
        (if a = 1 then 1 / √2 else if a = 2 then -(1 / √2) else 0) *
          (if b = 1 then 1 / √2 else if b = 2 then -(1 / √2) else 0) := fun a b ↦ by
    rw [map_add, Matrix.add_apply, normMatrix_def, ← he0,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
    dsimp [vStar]; simp only [he_inj.eq_iff, or_self]
  have hXStar_psd : XStar ∈ ProperCone.psdCone _ :=
    (ProperCone.psdCone _).add_mem
      (normMatrix_def _ _ ▸ ProperCone.symmSingle_self_mem_psdCone _)
      (ProperCone.outerSelf_mem_psdCone vStar)
  have hXStar_feas : XStar ∈ sosNonnegFeasibleSet 1 ![Q1] := by
    refine ⟨?_, fun i ↦ ?_, fun j ↦ ?_, hXStar_psd, ?_⟩
    · rw [inner_normMatrix_eq_apply, ← he0, hXStar_apply]; norm_num
    · fin_cases i; change inner ℝ Q1 XStar = 0
      rw [hQ1_inner, hXStar_apply 0 0, hXStar_apply 1 1, hXStar_apply 2 2]
      norm_num [← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · rw [ProperCone.mem_psdCone_iff]
      have hloc0 : (momentLocalizingSymm (MvPolynomial.X j) XStar).toMatrix = 0 := by
        ext β₁ β₂; rw [Matrix.zero_apply]
        have hdegX : polyHalfDegree (MvPolynomial.X j : MvPolynomial (Fin 2) ℝ) = 1 := by
          rw [polyHalfDegree_def, MvPolynomial.totalDegree_X]
        have hb1 : β₁.1 = 0 := eq_zero_of_finsupp_degree_eq_zero (by have := β₁.2; omega)
        have hb2 : β₂.1 = 0 := eq_zero_of_finsupp_degree_eq_zero (by have := β₂.2; omega)
        rw [toMatrix_momentLocalizingSymm_apply, hb1, hb2, add_zero, MvPolynomial.monomial_zero',
          map_one, mul_one]
        change rieszMapOfConsistent XStar (MvPolynomial.monomial (Finsupp.single j 1) 1) = 0
        rw [rieszMapOfConsistent, truncatedRieszMap_monomial 1 _ ⟨Finsupp.single j 1, by simp⟩]
        have hadd : (⟨0, by simp⟩ : BoundedDegreeIndex (Fin 2) 1).1 +
            (⟨Finsupp.single j 1, by simp⟩ : BoundedDegreeIndex (Fin 2) 1).1 =
            Finsupp.single j 1 := zero_add _
        rw [consistentMomentSeq_eq_of_add
          (consistencySubspace_homogExp_one_eq_top 2 ▸ Submodule.mem_top) hadd,
          homogUnivBoundedEquiv_symm_zero, ← he0]
        have hsucc : (homogUnivBoundedEquiv 2 1).symm ⟨Finsupp.single j 1, by simp⟩ = e j.succ := by
          apply Subtype.ext; apply Subtype.ext; ext q
          rw [homogUnivBoundedEquiv_symm_val]
          refine Fin.cases ?_ (fun i ↦ ?_) q
          · simp [e, Finsupp.sum_single_index]
          · simp only [liftHomogExp_succ, e, homogExpOneEquiv_val,
              Finsupp.single_apply, Fin.succ_inj]
        rw [hsucc, hXStar_apply]
        fin_cases j <;> norm_num
      rw [hloc0]; exact Matrix.PosSemidef.zero
    · rw [consistencySubspace_homogExp_one_eq_top 2]; exact Submodule.mem_top
  have h_sos_val : sosNonnegOptVal 1 Q0 ![Q1] = ((-1 / 2 : ℝ) : EReal) := by
    refine le_antisymm ?_ (le_infObjVal_iff.mpr fun X hX ↦ EReal.coe_le_coe_iff.mpr ?_)
    · rw [sosNonnegOptVal, infObjVal_def]
      refine le_trans (sInf_le ⟨XStar, hXStar_feas, rfl⟩) (le_of_eq (congrArg _ ?_))
      rw [hQ0_inner, hXStar_apply]; norm_num [← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · obtain ⟨hnorm, hQ1X, _, hXpsd, _⟩ := hX
      have h1 := hQ1X 0; rw [Matrix.cons_val_zero, hQ1_inner] at h1
      rw [inner_normMatrix_eq_apply, ← he0] at hnorm
      have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
        (ProperCone.mem_psdCone_iff.mp hXpsd)).2 (Pi.single (e 1) 1 + Pi.single (e 2) 1)
      have hdot : star (Pi.single (e 1) (1 : ℝ) + Pi.single (e 2) 1) ⬝ᵥ
          X.toMatrix *ᵥ (Pi.single (e 1) 1 + Pi.single (e 2) 1) =
          X.toMatrix (e 1) (e 1) + 2 * X.toMatrix (e 1) (e 2) + X.toMatrix (e 2) (e 2) := by
        rw [star_trivial, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
          Matrix.mulVec_single, Matrix.mulVec_single, single_dotProduct, single_dotProduct,
          single_dotProduct, single_dotProduct]
        simp only [MulOpposite.op_one, one_smul, Matrix.col_apply, one_mul,
          X.toMatrix_apply_comm (e 2) (e 1)]
        ring
      rw [hdot] at hquad
      rw [hQ0_inner]; linarith
  let YStar : Matrix.SymmFrobenius (Finset.univ : Finset (HomogExp 2 1)) :=
    normMatrix Finset.univ (Finset.mem_univ (leadExp 2 1)) +
      Matrix.SymmFrobenius.symmSingle (e 1) (e 1)
  have hY_apply : ∀ a b, YStar.toMatrix (e a) (e b) =
      (if a = 0 ∧ b = 0 then (1 : ℝ) else 0) + (if a = 1 ∧ b = 1 then 1 else 0) := fun a b ↦ by
    rw [map_add, Matrix.add_apply, normMatrix_def, ← he0,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    simp only [he_inj.eq_iff, or_self]
  have hYStar_feas : YStar ∈ polySdpFeasibleSet (Finset.univ : Finset (HomogExp 2 1))
      (Finset.mem_univ (leadExp 2 1))
      (nonnegSymmCone (Finset.univ : Finset (HomogExp 2 1)) : Set _)
      (0 : Matrix (Fin 0) _ ℝ) ![Q1] := by
    rw [mem_polySdpFeasibleSet_iff]
    refine ⟨?_, Matrix.ext fun i _ ↦ Fin.elim0 i, fun i ↦ ?_, ?_, ?_, ?_⟩
    · rw [inner_normMatrix_eq_apply, ← he0, hY_apply]; norm_num
    · fin_cases i; change inner ℝ Q1 YStar = 0
      rw [hQ1_inner, hY_apply 0 0, hY_apply 1 1, hY_apply 2 2]; norm_num
    · exact (ProperCone.psdCone _).add_mem
        (normMatrix_def _ _ ▸ ProperCone.symmSingle_self_mem_psdCone _)
        (ProperCone.symmSingle_self_mem_psdCone _)
    · refine SetLike.mem_coe.mpr (mem_nonnegSymmCone_iff.mpr fun α β ↦ ?_)
      rw [map_add, Matrix.add_apply, normMatrix_def,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
      split_ifs <;> norm_num
    · rw [consistencySubspace_homogExp_one_eq_top 2]; exact Submodule.mem_top
  have h_sdp_val : polySdpOptVal (Finset.univ : Finset (HomogExp 2 1))
      (Finset.mem_univ (leadExp 2 1))
      (nonnegSymmCone (Finset.univ : Finset (HomogExp 2 1)) : Set _)
      (0 : Matrix (Fin 0) _ ℝ) Q0 ![Q1] = (0 : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [polySdpOptVal_def, infObjVal_def]
      refine le_trans (sInf_le ⟨YStar, hYStar_feas, rfl⟩) (le_of_eq (congrArg _ ?_))
      rw [hQ0_inner, hY_apply 1 2]; norm_num
    · rw [polySdpOptVal_def, le_infObjVal_iff]; intro Y hY
      rw [mem_polySdpFeasibleSet_iff] at hY
      refine EReal.coe_le_coe_iff.mpr ?_
      rw [hQ0_inner]
      exact mem_nonnegSymmCone_iff.mp (SetLike.mem_coe.mp hY.2.2.2.2.1) _ _
  refine ⟨Q0, Q1, ?_, h_sos_val, h_sdp_val, ?_, ?_⟩
  · rw [h_sos_val]; exact EReal.bot_lt_coe _
  · rw [h_sos_val, h_sdp_val]; exact EReal.coe_lt_coe_iff.mpr (by norm_num)
  · rw [h_sdp_val]; exact EReal.coe_lt_top 0

end Papers.arxiv_2512_06359

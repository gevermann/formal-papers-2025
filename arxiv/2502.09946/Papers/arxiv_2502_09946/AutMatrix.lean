module

/- Source paper attribution (adapted work):
Hai Jin, "Graded automorphisms of quantum affine spaces",
arXiv:2502.09946 (https://arxiv.org/abs/2502.09946),
Proc. Amer. Math. Soc. (2025), DOI: https://doi.org/10.1090/proc/17093.
Copyright © 2025 Hai Jin.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Distributed without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author is implied. -/

public import PaperLib.Algebra.QuantumGroup.QuantumAffineSpace.Basic
public import PaperLib.RingTheory.GradedAlgebra.Equiv
public import Papers.arxiv_2502_09946.CompatiblePermutations

/-!
# Graded Automorphism Representation and Matrix Characterization

This module develops the faithful matrix representation of the graded automorphism group of a
multi-parameter quantum affine space $\mathcal{O}_{\mathbf{q}}(k^n)$, characterizes its image
$M(\mathcal{O}_{\mathbf{q}}(k^n)) \le \mathrm{GL}_n(k)$ via both the Alev–Chamarie equations and
the strengthened quadratic-vanishing criterion, establishes transpose invariance of
$M(\mathcal{O}_{\mathbf{q}}(k^n))$, and connects $M(\mathcal{O}_{\mathbf{q}}(k^n))$ with
compatible permutations and skeleton permutations.

For a parameter matrix `q : Matrix (Fin n) (Fin n) k` over a commutative semiring `k`, each graded
algebra automorphism `f : grade q ≃ₐᵍ[k] grade q` restricts to a `k`-linear automorphism of
`grade q 1`. Expressing this action in the generator basis `gradeOneBasis q` yields a faithful
group homomorphism `gradedAutRep q : (grade q ≃ₐᵍ[k] grade q) →* GL (Fin n) k`, sending `f` with
`f (gen i) = ∑ j, m i j • gen j` to `mᵀ`. Its range `autMatrixSubgroup q` is canonically
isomorphic to `grade q ≃ₐᵍ[k] grade q` via `gradedAutMulEquivAutMatrix q`.

Over a field `k`, `transposeGL_mem_autMatrixSubgroup_iff_alevChamarie` characterizes membership
`transposeGL m ∈ autMatrixSubgroup q` via the upper-triangular Alev–Chamarie equations. When
`q.IsMultAntisymmetric`, `alevChamarie_iff_all_indices` extends these equations to all index
tuples (over any commutative ring), `transposeGL_mem_autMatrixSubgroup_iff` strengthens them via a
`2 × 2` minor argument to `∀ i j s t, (q i j - q s t) * m.val i s * m.val j t = 0`, and
`mem_autMatrixSubgroup_tfae` deduces transpose closure of `autMatrixSubgroup q`. Finally,
`permMatrixGL_mem_autMatrixSubgroup` and `skeletonSet_subset_compatiblePermSubgroup` connect
`autMatrixSubgroup q` to `compatiblePermSubgroup q` and `skeletonSet`.

## Main declarations

* `QuantumAffineSpace.GradedAut`: the graded `k`-algebra automorphism group
  `grade q ≃ₐᵍ[k] grade q`.
* `QuantumAffineSpace.transposeGL`: matrix transposition on `GL (Fin n) k`.
* `QuantumAffineSpace.autMatrix`, `QuantumAffineSpace.gradedAutRep`,
  `QuantumAffineSpace.gradedAutRep_injective`: faithful matrix representation
  $\rho : \mathrm{Aut}_{\mathrm{gr}}(\mathcal{O}_{\mathbf{q}}(k^n)) \to \mathrm{GL}_n(k)$.
* `QuantumAffineSpace.autMatrixSubgroup`, `QuantumAffineSpace.gradedAutMulEquivAutMatrix`:
  matrix automorphism subgroup $M(\mathcal{O}_{\mathbf{q}}(k^n))$ and isomorphism
  $\mathrm{Aut}_{\mathrm{gr}}(\mathcal{O}_{\mathbf{q}}(k^n)) \cong
  M(\mathcal{O}_{\mathbf{q}}(k^n))$.
* `QuantumAffineSpace.transposeGL_mem_autMatrixSubgroup_iff_alevChamarie`,
  `QuantumAffineSpace.alevChamarie_iff_all_indices`: Alev–Chamarie matrix equations and their
  unrestricted-index equivalence.
* `QuantumAffineSpace.transposeGL_mem_autMatrixSubgroup_iff`,
  `QuantumAffineSpace.mem_autMatrixSubgroup_tfae`, `QuantumAffineSpace.mem_autMatrixSubgroup_iff`,
  `QuantumAffineSpace.transposeGL_mem_autMatrixSubgroup_iff_mem`: strengthened quadratic-vanishing
  characterization and transpose invariance of `autMatrixSubgroup q`.
* `QuantumAffineSpace.permMatrixGL_mem_autMatrixSubgroup`,
  `QuantumAffineSpace.skeletonSet_subset_compatiblePermSubgroup`: inclusion of compatible
  permutation matrices in `autMatrixSubgroup q` and of skeleton sets in `compatiblePermSubgroup q`.

## Source correspondence

* Section 2.1 (graded automorphism representation $\rho$ and subgroup
  $M(\mathcal{O}_{\mathbf{q}}(k^n))$): `QuantumAffineSpace.GradedAut`,
  `QuantumAffineSpace.autMatrix`, `QuantumAffineSpace.gradedAutRep`,
  `QuantumAffineSpace.gradedAutRep_apply_gen`, `QuantumAffineSpace.gradedAutRep_injective`,
  `QuantumAffineSpace.autMatrixSubgroup`, `QuantumAffineSpace.gradedAutMulEquivAutMatrix`.
* `\label{lemmaquantumplane1}`:
  `QuantumAffineSpace.transposeGL_mem_autMatrixSubgroup_iff_alevChamarie`.
* `\label{remarkquantumplane1}`: `QuantumAffineSpace.alevChamarie_iff_all_indices`.
* `\label{theoremquantumplane2}`: `QuantumAffineSpace.transposeGL_mem_autMatrixSubgroup_iff`.
* `\label{corollaryquantumplane}`: `QuantumAffineSpace.mem_autMatrixSubgroup_tfae`,
  `QuantumAffineSpace.mem_autMatrixSubgroup_iff`,
  `QuantumAffineSpace.transposeGL_mem_autMatrixSubgroup_iff_mem`.
* `\label{lemcon}`: `QuantumAffineSpace.permMatrixGL_mem_autMatrixSubgroup`,
  `QuantumAffineSpace.skeletonSet_subset_compatiblePermSubgroup`.

## Formalization Notes

In `\label{lemmaquantumplane1}` (`main.tex` lines 124–131), Equations `(2.1)` and `(2.2)` share a
single trailing quantifier `\forall 1 \le i < j \le n, 1 \le s < t \le n`, which leaves `s = n`
unconstrained in `(2.2)`; `transposeGL_mem_autMatrixSubgroup_iff_alevChamarie` and
`alevChamarie_iff_all_indices` repair `(2.2)` to `∀ s : Fin n` (matching the proof on lines
133–137 and `\label{remarkquantumplane1}` at lines 140–146; counterexample to the literal `s < t`
quantifier in `Examples.lean`).
-/

public section

open scoped Matrix GradedAlgebra

namespace QuantumAffineSpace

/-! ### 1. Matrix transposition on `GL (Fin n) k` -/

section TransposeGL

variable {n : ℕ} {k : Type*} [CommSemiring k]

/-- Matrix transposition on `GL (Fin n) k`, sending an invertible matrix `m` to `mᵀ` with inverse
`(m⁻¹)ᵀ`. -/
def transposeGL (m : GL (Fin n) k) : GL (Fin n) k where
  val := m.valᵀ
  inv := m.invᵀ
  val_inv := by rw [← Matrix.transpose_mul, m.inv_val, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, m.val_inv, Matrix.transpose_one]

theorem transposeGL_def (m : GL (Fin n) k) :
    transposeGL m =
      ⟨m.valᵀ, m.invᵀ,
        by rw [← Matrix.transpose_mul, m.inv_val, Matrix.transpose_one],
        by rw [← Matrix.transpose_mul, m.val_inv, Matrix.transpose_one]⟩ := by rfl

@[simp, grind =]
theorem coe_transposeGL (m : GL (Fin n) k) :
    (transposeGL m : Matrix (Fin n) (Fin n) k) = m.valᵀ := by rfl

@[simp, grind =]
theorem transposeGL_transposeGL (m : GL (Fin n) k) :
    transposeGL (transposeGL m) = m :=
  Units.ext (Matrix.transpose_transpose m.val)

@[simp]
theorem transposeGL_one : transposeGL (1 : GL (Fin n) k) = 1 :=
  Units.ext Matrix.transpose_one

theorem transposeGL_mul (m₁ m₂ : GL (Fin n) k) :
    transposeGL (m₁ * m₂) = transposeGL m₂ * transposeGL m₁ :=
  Units.ext (Matrix.transpose_mul m₁.val m₂.val)

/-- Matrix transposition on `GL (Fin n) k` commutes with inversion. -/
theorem transposeGL_inv (m : GL (Fin n) k) :
    transposeGL m⁻¹ = (transposeGL m)⁻¹ := by
  apply Units.ext
  rfl

theorem transposeGL_injective : Function.Injective (transposeGL (n := n) (k := k)) :=
  Function.LeftInverse.injective transposeGL_transposeGL

end TransposeGL

/-! ### 2. Graded automorphism group and faithful representation `ρ` -/

section Representation

variable {n : ℕ} {k : Type*} [CommSemiring k]

/-- The graded `k`-algebra automorphism group
$\mathrm{Aut}_{\mathrm{gr}}(\mathcal{O}_{\mathbf{q}}(k^n))$ of a multi-parameter quantum affine
space. -/
abbrev GradedAut (q : Matrix (Fin n) (Fin n) k) := grade q ≃ₐᵍ[k] grade q

variable (q : Matrix (Fin n) (Fin n) k)

/-- The matrix of a graded automorphism `f` acting on `grade q 1` in the basis `gradeOneBasis q`,
packaged in `GL (Fin n) k`. If `f (gen i) = ∑ j, m i j • gen j`, then `autMatrix q f = mᵀ`. -/
noncomputable def autMatrix (f : GradedAut q) : GL (Fin n) k where
  val := LinearMap.toMatrix (gradeOneBasis q) (gradeOneBasis q) (f.gradedLinearEquiv 1).toLinearMap
  inv := LinearMap.toMatrix (gradeOneBasis q) (gradeOneBasis q)
    (f.gradedLinearEquiv 1).symm.toLinearMap
  val_inv := by
    rw [← LinearMap.toMatrix_comp (gradeOneBasis q) (gradeOneBasis q) (gradeOneBasis q),
      LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
      LinearMap.toMatrix_id]
  inv_val := by
    rw [← LinearMap.toMatrix_comp (gradeOneBasis q) (gradeOneBasis q) (gradeOneBasis q),
      LinearEquiv.comp_coe, LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap,
      LinearMap.toMatrix_id]

theorem autMatrix_def (f : GradedAut q) :
    (autMatrix q f).val =
      LinearMap.toMatrix (gradeOneBasis q) (gradeOneBasis q)
        (f.gradedLinearEquiv 1).toLinearMap := by rfl

@[simp, grind =]
theorem autMatrix_val_apply (f : GradedAut q) (j i : Fin n) :
    (autMatrix q f).val j i = coeff (Pi.single j 1) (f (gen i)) := by
  rw [autMatrix_def, LinearMap.toMatrix_apply, gradeOneBasis_apply,
    LinearEquiv.coe_toLinearMap, gradeOneBasis_repr_apply,
    GradedAlgEquiv.coe_gradedLinearEquiv_apply]

/-- The faithful matrix representation
$\rho : \mathrm{Aut}_{\mathrm{gr}}(\mathcal{O}_{\mathbf{q}}(k^n)) \to \mathrm{GL}_n(k)$ sending
a graded automorphism `f` to its coordinate matrix `autMatrix q f` on `grade q 1` in the basis
`gradeOneBasis q`. -/
noncomputable def gradedAutRep : GradedAut q →* GL (Fin n) k where
  toFun := autMatrix q
  map_one' := by
    apply Units.ext
    rw [autMatrix_def, GradedAlgEquiv.one_def, GradedAlgEquiv.gradedLinearEquiv_refl,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id]
    rfl
  map_mul' f g := by
    apply Units.ext
    rw [Units.val_mul, autMatrix_def, autMatrix_def, autMatrix_def, GradedAlgEquiv.mul_def,
      GradedAlgEquiv.gradedLinearEquiv_trans, ← LinearEquiv.comp_coe,
      LinearMap.toMatrix_comp (gradeOneBasis q) (gradeOneBasis q) (gradeOneBasis q)]

theorem gradedAutRep_def :
    (gradedAutRep q : GradedAut q → GL (Fin n) k) = autMatrix q := by rfl

@[simp, grind =]
theorem gradedAutRep_apply (f : GradedAut q) :
    gradedAutRep q f = autMatrix q f := by rfl

/-- Action of a graded automorphism `f` on a generator `gen i` in terms of `gradedAutRep q f`:
`f (gen i) = ∑ j, (gradedAutRep q f).val j i • gen j`. -/
theorem gradedAutRep_apply_gen (f : GradedAut q) (i : Fin n) :
    f (gen i) = ∑ j : Fin n, (gradedAutRep q f).val j i • (gen j : QuantumAffineSpace q) := by
  have h1 : f.gradedLinearEquiv 1 (gradeOneBasis q i) =
      ∑ j : Fin n, (gradedAutRep q f).val j i • gradeOneBasis q j := by
    have hsum := ((gradeOneBasis q).sum_repr (f.gradedLinearEquiv 1 (gradeOneBasis q i))).symm
    refine hsum.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    congr 1
    rw [gradedAutRep_apply, autMatrix_val_apply, gradeOneBasis_repr_apply,
      GradedAlgEquiv.coe_gradedLinearEquiv_apply, gradeOneBasis_apply]
  have hcoe := congr_arg Subtype.val h1
  simpa only [GradedAlgEquiv.coe_gradedLinearEquiv_apply, gradeOneBasis_apply,
    Submodule.coe_sum, SetLike.val_smul] using hcoe

/-- Equivalently, in terms of `m = (gradedAutRep q f).valᵀ`, `f (gen i) = ∑ j, m i j • gen j`. -/
theorem gradedAutRep_transpose_apply_gen (f : GradedAut q) (i : Fin n) :
    f (gen i) = ∑ j : Fin n, (gradedAutRep q f).valᵀ i j • (gen j : QuantumAffineSpace q) :=
  gradedAutRep_apply_gen q f i

/-- The matrix representation `gradedAutRep q` of graded automorphisms is faithful (injective). -/
theorem gradedAutRep_injective : Function.Injective (gradedAutRep q) := by
  intro f g hfg
  apply GradedAlgEquiv.toGradedAlgHom_injective
  apply gradedAlgHom_ext
  intro i
  change f (gen i) = g (gen i)
  rw [gradedAutRep_apply_gen q f i, gradedAutRep_apply_gen q g i, hfg]

/-- The matrix subgroup $M(\mathcal{O}_{\mathbf{q}}(k^n)) \le \mathrm{GL}_n(k)$ given by the
image of the graded automorphism representation `gradedAutRep q`. -/
noncomputable def autMatrixSubgroup : Subgroup (GL (Fin n) k) :=
  (gradedAutRep q).range

theorem autMatrixSubgroup_def :
    autMatrixSubgroup q = (gradedAutRep q).range := by rfl

@[simp, grind =]
theorem mem_autMatrixSubgroup_iff_exists {g : GL (Fin n) k} :
    g ∈ autMatrixSubgroup q ↔ ∃ f : GradedAut q, gradedAutRep q f = g := by rfl

/-- Canonical group isomorphism
$\mathrm{Aut}_{\mathrm{gr}}(\mathcal{O}_{\mathbf{q}}(k^n)) \cong M(\mathcal{O}_{\mathbf{q}}(k^n))$
induced by the faithful representation `gradedAutRep q`. -/
noncomputable def gradedAutMulEquivAutMatrix :
    GradedAut q ≃* autMatrixSubgroup q :=
  (MulEquiv.ofBijective (gradedAutRep q).rangeRestrict
    ⟨fun _ _ h ↦ gradedAutRep_injective q (congr_arg Subtype.val h),
      (gradedAutRep q).rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr (autMatrixSubgroup_def q).symm)

theorem gradedAutMulEquivAutMatrix_def :
    gradedAutMulEquivAutMatrix q =
      (MulEquiv.ofBijective (gradedAutRep q).rangeRestrict
        ⟨fun _ _ h ↦ gradedAutRep_injective q (congr_arg Subtype.val h),
          (gradedAutRep q).rangeRestrict_surjective⟩).trans
        (MulEquiv.subgroupCongr (autMatrixSubgroup_def q).symm) := by rfl

@[simp, grind =]
theorem coe_gradedAutMulEquivAutMatrix_apply (f : GradedAut q) :
    ((gradedAutMulEquivAutMatrix q f : autMatrixSubgroup q) : GL (Fin n) k) =
      gradedAutRep q f := by rfl

@[simp, grind =]
theorem autMatrix_gradedAutMulEquivAutMatrix_symm (g : autMatrixSubgroup q) :
    autMatrix q ((gradedAutMulEquivAutMatrix q).symm g) = g.1 := by
  have h := congr_arg Subtype.val ((gradedAutMulEquivAutMatrix q).apply_symm_apply g)
  simpa only [coe_gradedAutMulEquivAutMatrix_apply, gradedAutRep_apply] using h

theorem gradedAutRep_gradedAutMulEquivAutMatrix_symm (g : autMatrixSubgroup q) :
    gradedAutRep q ((gradedAutMulEquivAutMatrix q).symm g) = g.1 :=
  autMatrix_gradedAutMulEquivAutMatrix_symm q g

end Representation

/-! ### 3. Alev–Chamarie equations and Remark on unrestricted indices -/

section AlevChamarie

variable {n : ℕ} {k : Type*} [Field k]

private theorem finite_totalDeg_eq (d : ℕ) :
    Set.Finite {α : Fin n → ℕ | totalDeg α = d} := by
  have hsub : {α : Fin n → ℕ | totalDeg α = d} ⊆
      Set.pi Set.univ fun _ : Fin n ↦ Set.Iic d := by
    intro α hα i _
    have hle : α i ≤ totalDeg α :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    exact hα ▸ hle
  exact (Set.Finite.pi fun _ ↦ Set.finite_Iic d).subset hsub

private theorem finiteDimensional_grade (q : Matrix (Fin n) (Fin n) k) (d : ℕ) :
    FiniteDimensional k ↥(grade q d) := by
  classical
  let s : Finset (Fin n → ℕ) := (finite_totalDeg_eq d).toFinset
  let v : s → ↥(grade q d) :=
    fun α ↦ ⟨basis α.1, by
      have hα : totalDeg α.1 = d := (Set.Finite.mem_toFinset _).mp α.2
      simpa [hα] using basis_mem_grade q α.1⟩
  have hspan : Submodule.span k (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hxsum : x = x.toFinsupp.sum fun α r ↦ r • basis α := eq_sum_toFinsupp x
    have hmem : ∀ α ∈ x.toFinsupp.support, α ∈ s := by
      intro α hα
      rw [Set.Finite.mem_toFinset]
      change totalDeg α = d
      by_contra hne
      exact (Finsupp.mem_support_iff.mp hα) (hx α hne)
    have hsub : (⟨x, hx⟩ : ↥(grade q d)) =
        ∑ α ∈ x.toFinsupp.support.attach,
          x.toFinsupp α.1 • v ⟨α.1, hmem α.1 α.2⟩ := by
      apply Subtype.ext
      change x = ((∑ α ∈ x.toFinsupp.support.attach,
        x.toFinsupp α.1 • v ⟨α.1, hmem α.1 α.2⟩ : ↥(grade q d)) : QuantumAffineSpace q)
      rw [Submodule.coe_sum]
      calc
        x = ∑ α ∈ x.toFinsupp.support, x.toFinsupp α • basis α := hxsum
        _ = ∑ α ∈ x.toFinsupp.support.attach, x.toFinsupp α.1 • basis α.1 :=
          (Finset.sum_attach x.toFinsupp.support fun α ↦ x.toFinsupp α • basis α).symm
        _ = ∑ α ∈ x.toFinsupp.support.attach,
              ((x.toFinsupp α.1 • v ⟨α.1, hmem α.1 α.2⟩ : ↥(grade q d)) : QuantumAffineSpace q) :=
          rfl
    rw [hsub]
    refine Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨⟨α.1, hmem α.1 α.2⟩, rfl⟩
  exact Module.Finite.of_fg_top ⟨Finset.univ.image v, by simpa [Finset.coe_image] using hspan⟩

private theorem totalDeg_eq_two_iff (α : Fin n → ℕ) :
    totalDeg α = 2 ↔ ∃ s t : Fin n, s ≤ t ∧ α = Pi.single s 1 + Pi.single t 1 := by
  constructor
  · intro h
    have hex1 : ∃ s : Fin n, α s ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : totalDeg α = 0 := by simp [totalDeg_def, hall]
      omega
    obtain ⟨s, hs⟩ := hex1
    let β : Fin n → ℕ := fun i ↦ if i = s then α s - 1 else α i
    have hα : α = Pi.single s 1 + β := by
      ext i
      by_cases hi : i = s
      · subst hi
        simp only [β, Pi.add_apply, Pi.single_eq_same, ↓reduceIte]
        omega
      · simp [β, hi]
    have hβdeg : totalDeg β = 1 := by
      have hsum : totalDeg α = 1 + totalDeg β := by
        rw [hα, totalDeg_add, totalDeg_single]
      omega
    obtain ⟨t, ht⟩ := (totalDeg_eq_one_iff β).mp hβdeg
    rcases le_total s t with hst | hts
    · exact ⟨s, t, hst, by rw [hα, ht]⟩
    · exact ⟨t, s, hts, by rw [hα, ht, add_comm]⟩
  · rintro ⟨s, t, _, rfl⟩
    simp

private theorem sum_gen_mul_comm_iff {q : Matrix (Fin n) (Fin n) k} (m : Matrix (Fin n) (Fin n) k)
    (i j : Fin n) :
    (∑ a : Fin n, m j a • (gen a : QuantumAffineSpace q)) *
        (∑ b : Fin n, m i b • (gen b : QuantumAffineSpace q)) =
      q i j • ((∑ a : Fin n, m i a • (gen a : QuantumAffineSpace q)) *
        (∑ b : Fin n, m j b • (gen b : QuantumAffineSpace q))) ↔
      (∀ s t : Fin n, s < t →
        (q i j - q s t) * m i s * m j t = (1 - q i j * q s t) * m j s * m i t) ∧
      (∀ s : Fin n, (q i j - 1) * m i s * m j s = 0) := by
  let lhs : QuantumAffineSpace q :=
    (∑ a : Fin n, m j a • (gen a : QuantumAffineSpace q)) *
      (∑ b : Fin n, m i b • (gen b : QuantumAffineSpace q))
  let rhs : QuantumAffineSpace q :=
    q i j • ((∑ a : Fin n, m i a • (gen a : QuantumAffineSpace q)) *
      (∑ b : Fin n, m j b • (gen b : QuantumAffineSpace q)))
  have hmem_sum (u : Fin n → k) :
      (∑ a : Fin n, u a • (gen a : QuantumAffineSpace q)) ∈ grade q 1 :=
    Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (gen_mem_grade_one q a)
  have hlhs2 : lhs ∈ grade q 2 := SetLike.mul_mem_graded (hmem_sum (m j)) (hmem_sum (m i))
  have hrhs2 : rhs ∈ grade q 2 :=
    Submodule.smul_mem _ _ (SetLike.mul_mem_graded (hmem_sum (m i)) (hmem_sum (m j)))
  change lhs = rhs ↔ _
  constructor
  · intro h
    refine ⟨fun s t hst ↦ ?_, fun s ↦ ?_⟩
    · have hc := congr_arg (coeff (Pi.single s 1 + Pi.single t 1)) h
      simp only [lhs, rhs, map_smul, coeff_sum_mul_sum_of_lt _ _ hst, smul_eq_mul] at hc
      linear_combination -hc
    · have hc := congr_arg (coeff (Pi.single s 1 + Pi.single s 1)) h
      simp only [lhs, rhs, map_smul, coeff_sum_mul_sum_same, smul_eq_mul] at hc
      linear_combination -hc
  · rintro ⟨h1, h2⟩
    apply ext_coeff
    intro α
    by_cases hdeg : totalDeg α = 2
    · obtain ⟨s, t, hst, rfl⟩ := (totalDeg_eq_two_iff α).mp hdeg
      rcases lt_or_eq_of_le hst with hlt | rfl
      · simp only [lhs, rhs, map_smul, coeff_sum_mul_sum_of_lt _ _ hlt, smul_eq_mul]
        have heq := h1 s t hlt
        linear_combination -heq
      · simp only [lhs, rhs, map_smul, coeff_sum_mul_sum_same, smul_eq_mul]
        have heq := h2 s
        linear_combination -heq
    · rw [hlhs2 α hdeg, hrhs2 α hdeg]

private theorem gradedEnd_bijective_of_gradeOne_surjective {q : Matrix (Fin n) (Fin n) k}
    (φ : grade q →ₐᵍ[k] grade q)
    (hgen : ∀ i : Fin n, ∃ x : QuantumAffineSpace q, φ x = gen i) :
    Function.Bijective φ := by
  have hsurj : Function.Surjective φ := by
    intro y
    induction y using QuantumAffineSpace.induction_on with
    | zero => exact ⟨0, map_zero φ⟩
    | add u v hu hv =>
      obtain ⟨xu, rfl⟩ := hu
      obtain ⟨xv, rfl⟩ := hv
      exact ⟨xu + xv, map_add φ xu xv⟩
    | basis_smul α r =>
      have hprod : ∀ l : List (Fin n),
          ∃ x : QuantumAffineSpace q,
            φ x = (l.map fun i ↦ (gen i : QuantumAffineSpace q) ^ α i).prod := by
        intro l
        induction l with
        | nil => exact ⟨1, map_one φ⟩
        | cons a t ih =>
          obtain ⟨xa, hxa⟩ := hgen a
          obtain ⟨xt, hxt⟩ := ih
          refine ⟨xa ^ α a * xt, ?_⟩
          rw [List.map_cons, List.prod_cons, map_mul, map_pow, hxa, hxt]
      obtain ⟨x, hx⟩ := hprod (List.finRange n)
      refine ⟨r • x, ?_⟩
      rw [map_smul, hx, ← basis_eq_list_prod α]
  have hdeg_bij : ∀ d : ℕ, Function.Bijective (fun x : ↥(grade q d) ↦
      (⟨φ x.1, φ.map_mem x.2⟩ : ↥(grade q d))) := by
    intro d
    have : FiniteDimensional k ↥(grade q d) := finiteDimensional_grade q d
    let φd : ↥(grade q d) →ₗ[k] ↥(grade q d) :=
      { toFun := fun x ↦ ⟨φ x.1, φ.map_mem x.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add φ x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (map_smul φ r x.1) }
    have hdeg_surj : Function.Surjective φd := by
      rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := hsurj y
      refine ⟨DirectSum.decompose (grade q) x d, Subtype.ext ?_⟩
      change φ (DirectSum.decompose (grade q) x d : QuantumAffineSpace q) = y
      rw [map_directSumDecompose (grade q) (grade q) φ, hx,
        DirectSum.decompose_of_mem_same (grade q) hy]
    exact ⟨LinearMap.injective_iff_surjective.mpr hdeg_surj, hdeg_surj⟩
  refine ⟨fun x₁ x₂ h ↦ ?_, hsurj⟩
  apply (DirectSum.decompose (grade q)).injective
  refine DFinsupp.ext fun d ↦ ?_
  apply (hdeg_bij d).1
  apply Subtype.ext
  change φ (DirectSum.decompose (grade q) x₁ d : QuantumAffineSpace q) =
    φ (DirectSum.decompose (grade q) x₂ d : QuantumAffineSpace q)
  rw [map_directSumDecompose (grade q) (grade q) φ,
    map_directSumDecompose (grade q) (grade q) φ, h]

/-- Alev–Chamarie matrix criterion: for any parameter matrix `q` over a field `k` and
`m : GL (Fin n) k`, the transpose `transposeGL m` lies in `autMatrixSubgroup q` if and only if
`m` satisfies the upper-triangular Alev–Chamarie equations
`(q i j - q s t) * m.val i s * m.val j t = (1 - q i j * q s t) * m.val j s * m.val i t` and
`(q i j - 1) * m.val i s * m.val j s = 0` for `i < j` and `s < t`. -/
theorem transposeGL_mem_autMatrixSubgroup_iff_alevChamarie {q : Matrix (Fin n) (Fin n) k}
    (m : GL (Fin n) k) :
    transposeGL m ∈ autMatrixSubgroup q ↔
      (∀ i j s t : Fin n, i < j → s < t →
        (q i j - q s t) * m.val i s * m.val j t =
          (1 - q i j * q s t) * m.val j s * m.val i t) ∧
      (∀ i j s : Fin n, i < j → (q i j - 1) * m.val i s * m.val j s = 0) := by
  constructor
  · rintro ⟨f, hf⟩
    have hfgen (i : Fin n) :
        f (gen i) = ∑ s : Fin n, m.val i s • (gen s : QuantumAffineSpace q) := by
      rw [gradedAutRep_apply_gen q f i, hf]
      rfl
    have hcomm (i j : Fin n) (hij : i < j) :=
      (sum_gen_mul_comm_iff (q := q) m.val i j).mp (by
        have hrel := congr_arg f (gen_mul_gen_of_lt (q := q) hij)
        simpa only [map_mul, map_smul, hfgen] using hrel)
    exact ⟨fun i j s t hij hst ↦ (hcomm i j hij).1 s t hst,
      fun i j s hij ↦ (hcomm i j hij).2 s⟩
  · rintro ⟨h1, h2⟩
    let img : Fin n → QuantumAffineSpace q :=
      fun i ↦ ∑ s : Fin n, m.val i s • (gen s : QuantumAffineSpace q)
    have himg₁ (i : Fin n) : img i ∈ grade q 1 :=
      Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (gen_mem_grade_one q s)
    have himg_comm (i j : Fin n) (hij : i < j) :
        img j * img i = q i j • (img i * img j) :=
      (sum_gen_mul_comm_iff (q := q) m.val i j).mpr
        ⟨fun s t hst ↦ h1 i j s t hij hst, fun s ↦ h2 i j s hij⟩
    let φ : grade q →ₐᵍ[k] grade q := liftGradedAlgHom img himg₁ himg_comm
    have hφgen (a : Fin n) : φ (gen a) = img a := liftGradedAlgHom_gen img himg₁ himg_comm a
    have hgen : ∀ i : Fin n, ∃ x : QuantumAffineSpace q, φ x = gen i := by
      intro i
      refine ⟨∑ a : Fin n, (m⁻¹ : GL (Fin n) k).val i a • (gen a : QuantumAffineSpace q), ?_⟩
      rw [map_sum]
      simp only [map_smul, hφgen, img, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hinner (s : Fin n) :
          (∑ a : Fin n, ((m⁻¹ : GL (Fin n) k).val i a * m.val a s) •
              (gen s : QuantumAffineSpace q)) =
            (if i = s then (1 : k) else 0) • (gen s : QuantumAffineSpace q) := by
        rw [← Finset.sum_smul]
        congr 1
        have hmul := congr_fun (congr_fun m.inv_val i) s
        simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
      simp only [hinner, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
    let f : GradedAut q := GradedAlgEquiv.ofBijective φ
      (gradedEnd_bijective_of_gradeOne_surjective φ hgen)
    refine ⟨f, Units.ext <| Matrix.ext fun s i ↦ ?_⟩
    rw [gradedAutRep_apply, autMatrix_val_apply, coe_transposeGL, Matrix.transpose_apply]
    have hf_gen : f (gen i) = img i := by
      simpa [f] using hφgen i
    rw [hf_gen]
    simp only [img, map_sum, map_smul, coeff_gen, smul_eq_mul]
    rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hbs
      have hne : (Pi.single b (1 : ℕ) : Fin n → ℕ) ≠ Pi.single s 1 := fun heq ↦ by
        have hb := congr_fun heq b
        simp [Pi.single_eq_of_ne hbs] at hb
      simp [hne]
    · intro hs
      exact absurd (Finset.mem_univ s) hs

/-- For a multiplicatively antisymmetric parameter matrix `q` over a commutative ring `R` and any
`m : Matrix (Fin n) (Fin n) R`, the upper-triangular Alev–Chamarie equations (`i < j`, `s < t`)
are equivalent to the same equations for all `i, j, s, t : Fin n`. -/
theorem alevChamarie_iff_all_indices {R : Type*} [CommRing R] {q : Matrix (Fin n) (Fin n) R}
    (hq : q.IsMultAntisymmetric) (m : Matrix (Fin n) (Fin n) R) :
    ((∀ i j s t : Fin n, i < j → s < t →
        (q i j - q s t) * m i s * m j t = (1 - q i j * q s t) * m j s * m i t) ∧
      (∀ i j s : Fin n, i < j → (q i j - 1) * m i s * m j s = 0)) ↔
    ((∀ i j s t : Fin n,
        (q i j - q s t) * m i s * m j t = (1 - q i j * q s t) * m j s * m i t) ∧
      (∀ i j s : Fin n, (q i j - 1) * m i s * m j s = 0)) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hdiag (i j s : Fin n) : (q i j - 1) * m i s * m j s = 0 := by
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact h2 i j s hij
      · rw [hq.diag i]; ring
      · have h0 := h2 j i s hji
        have hmul := hq.mul_swap i j
        calc
          (q i j - 1) * m i s * m j s
              = -q i j * ((q j i - 1) * m j s * m i s) + (q i j * q j i - 1) * m i s * m j s := by
                ring
          _ = 0 := by rw [h0, hmul]; ring
    refine ⟨fun i j s t ↦ ?_, hdiag⟩
    have hswap_st {a b c d : Fin n}
        (h : (q a b - q c d) * m a c * m b d = (1 - q a b * q c d) * m b c * m a d) :
        (q a b - q d c) * m a d * m b c = (1 - q a b * q d c) * m b d * m a c := by
      have hmul := hq.mul_swap c d
      have h1' : (q a b * q c d - 1) * m b c * m a d = (q c d - q a b) * m a c * m b d := by
        linear_combination h
      calc
        (q a b - q d c) * m a d * m b c
            = q d c * ((q a b * q c d - 1) * m b c * m a d)
              - q a b * (q c d * q d c - 1) * m a d * m b c := by ring
        _ = q d c * ((q c d - q a b) * m a c * m b d) := by rw [h1', hmul]; ring
        _ = (1 - q a b * q d c) * m b d * m a c + (q c d * q d c - 1) * m a c * m b d := by ring
        _ = (1 - q a b * q d c) * m b d * m a c := by rw [hmul]; ring
    have hswap_ij {a b c d : Fin n}
        (h : (q a b - q c d) * m a c * m b d = (1 - q a b * q c d) * m b c * m a d) :
        (q b a - q c d) * m b c * m a d = (1 - q b a * q c d) * m a c * m b d := by
      have hmul := hq.mul_swap a b
      calc
        (q b a - q c d) * m b c * m a d
            = q b a * ((1 - q a b * q c d) * m b c * m a d)
              + (q a b * q b a - 1) * q c d * m b c * m a d := by ring
        _ = q b a * ((q a b - q c d) * m a c * m b d) := by rw [← h, hmul]; ring
        _ = (1 - q b a * q c d) * m a c * m b d + (q a b * q b a - 1) * m a c * m b d := by ring
        _ = (1 - q b a * q c d) * m a c * m b d := by rw [hmul]; ring
    have hlt_all {a b c d : Fin n} (hab : a < b) :
        (q a b - q c d) * m a c * m b d = (1 - q a b * q c d) * m b c * m a d := by
      rcases lt_trichotomy c d with hcd | rfl | hdc
      · exact h1 a b c d hab hcd
      · rw [hq.diag c]
        have h0 := hdiag a b c
        linear_combination 2 * h0
      · exact hswap_st (h1 a b d c hab hdc)
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hlt_all hij
    · rw [hq.diag i]; ring
    · exact hswap_ij (hlt_all hji)
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j s t _ _ ↦ h1 i j s t, fun i j s _ ↦ h2 i j s⟩

end AlevChamarie

/-! ### 4. Quadratic-vanishing characterization and transpose closure -/

section Characterization

variable {n : ℕ} {k : Type*} [Field k]

private theorem exists_minor_ne_zero_of_ne {m : GL (Fin n) k} {i s t : Fin n}
    (hst : s ≠ t) (hmis : m.val i s ≠ 0) :
    ∃ h : Fin n, m.val h s * m.val i t - m.val i s * m.val h t ≠ 0 := by
  by_contra hall
  push Not at hall
  let v : Fin n → k := Pi.single s (m.val i t) - Pi.single t (m.val i s)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have ht := congr_fun hv0 t
    simp only [v, Pi.sub_apply, Pi.single_eq_of_ne hst.symm, Pi.single_eq_same, zero_sub,
      Pi.zero_apply, neg_eq_zero] at ht
    exact hmis ht
  have hmul : m.val.mulVec v = 0 := by
    ext h
    simp only [v, Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_single, Pi.zero_apply]
    have hh : m.val h s * m.val i t = m.val i s * m.val h t := sub_eq_zero.mp (hall h)
    calc
      m.val h s * m.val i t - m.val h t * m.val i s
          = m.val h s * m.val i t - m.val i s * m.val h t := by ring
      _ = 0 := sub_eq_zero.mpr hh
  have hv0 : v = 0 := by
    calc
      v = (1 : Matrix (Fin n) (Fin n) k).mulVec v := (Matrix.one_mulVec v).symm
      _ = (m.inv * m.val).mulVec v := by rw [m.inv_val]
      _ = m.inv.mulVec (m.val.mulVec v) := (Matrix.mulVec_mulVec v m.inv m.val).symm
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  exact hv_ne hv0

/-- Strengthened characterization of $M(\mathcal{O}_{\mathbf{q}}(k^n))$: for a multiplicatively
antisymmetric matrix `q` over a field `k` and `m : GL (Fin n) k`, `transposeGL m` lies in
`autMatrixSubgroup q` if and only if `(q i j - q s t) * m.val i s * m.val j t = 0` for all
`i, j, s, t : Fin n`. -/
theorem transposeGL_mem_autMatrixSubgroup_iff {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) (m : GL (Fin n) k) :
    transposeGL m ∈ autMatrixSubgroup q ↔
      ∀ i j s t : Fin n, (q i j - q s t) * m.val i s * m.val j t = 0 := by
  rw [transposeGL_mem_autMatrixSubgroup_iff_alevChamarie m,
    alevChamarie_iff_all_indices hq m.val]
  constructor
  · rintro ⟨h1, h2⟩ i j s t
    by_contra hne
    have hne_rhs : (1 - q i j * q s t) * m.val j s * m.val i t ≠ 0 := by
      rwa [← h1 i j s t]
    have hmis : m.val i s ≠ 0 := fun h ↦ hne (by simp [h])
    have hmjt : m.val j t ≠ 0 := fun h ↦ hne (by simp [h])
    have hmjs : m.val j s ≠ 0 := fun h ↦ hne_rhs (by simp [h])
    have hmit : m.val i t ≠ 0 := fun h ↦ hne_rhs (by simp [h])
    have hst : s ≠ t := by
      intro hst_eq
      subst hst_eq
      have h0 : (q i j - q s s) * m.val i s * m.val j s = 0 := by
        rw [hq.diag s]
        exact h2 i j s
      exact hne h0
    have hqij : q i j = 1 := by
      have h0 := h2 i j s
      have hprod : m.val i s * m.val j s ≠ 0 := mul_ne_zero hmis hmjs
      have hsub : q i j - 1 = 0 := by
        by_contra hsub
        exact mul_ne_zero hsub hprod (by rw [← mul_assoc]; exact h0)
      exact sub_eq_zero.mp hsub
    have hqst_ne : 1 - q s t ≠ 0 := by
      intro h0
      have hqst : q s t = 1 := (sub_eq_zero.mp h0).symm
      exact hne (by rw [hqij, hqst]; ring)
    obtain ⟨h, hh⟩ := exists_minor_ne_zero_of_ne hst hmis
    have hmhs_or : m.val h s ≠ 0 ∨ m.val h t ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact hh (by rw [hboth.1, hboth.2]; ring)
    have hqhi : q h i = 1 := by
      rcases hmhs_or with hmhs | hmht
      · have h0 := h2 h i s
        have hsub : q h i - 1 = 0 := by
          by_contra hsub
          exact mul_ne_zero hsub (mul_ne_zero hmhs hmis) (by rw [← mul_assoc]; exact h0)
        exact sub_eq_zero.mp hsub
      · have h0 := h2 h i t
        have hsub : q h i - 1 = 0 := by
          by_contra hsub
          exact mul_ne_zero hsub (mul_ne_zero hmht hmit) (by rw [← mul_assoc]; exact h0)
        exact sub_eq_zero.mp hsub
    have hrel := h1 h i s t
    rw [hqhi, one_mul] at hrel
    have hfactor : (1 - q s t) * (m.val h s * m.val i t - m.val i s * m.val h t) = 0 := by
      linear_combination hrel
    exact hh ((mul_eq_zero.mp hfactor).resolve_left hqst_ne)
  · intro h
    refine ⟨fun i j s t ↦ ?_, fun i j s ↦ ?_⟩
    · have hl : (q i j - q s t) * m.val i s * m.val j t = 0 := h i j s t
      have hji : (q j i - q s t) * m.val j s * m.val i t = 0 := h j i s t
      have hmul := hq.mul_swap i j
      have hr : (1 - q i j * q s t) * m.val j s * m.val i t = 0 := by
        calc
          (1 - q i j * q s t) * m.val j s * m.val i t
              = q i j * ((q j i - q s t) * m.val j s * m.val i t)
                - (q i j * q j i - 1) * m.val j s * m.val i t := by ring
          _ = 0 := by rw [hji, hmul]; ring
      rw [hl, hr]
    · simpa only [hq.diag s] using h i j s s

/-- Three-way equivalence for membership in $M(\mathcal{O}_{\mathbf{q}}(k^n))$ over a field `k`
with multiplicatively antisymmetric `q`, showing in particular that `autMatrixSubgroup q` is closed
under matrix transposition. -/
theorem mem_autMatrixSubgroup_tfae {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) (m : GL (Fin n) k) :
    List.TFAE
      [ transposeGL m ∈ autMatrixSubgroup q,
        m ∈ autMatrixSubgroup q,
        ∀ i j s t : Fin n, (q i j - q s t) * m.val i s * m.val j t = 0 ] := by
  tfae_have 1 ↔ 3 := transposeGL_mem_autMatrixSubgroup_iff hq m
  tfae_have 2 ↔ 3 := by
    have h := transposeGL_mem_autMatrixSubgroup_iff hq (transposeGL m)
    rw [transposeGL_transposeGL] at h
    rw [h]
    constructor
    · intro h' i j s t
      have hswap := h' s t i j
      simp only [coe_transposeGL, Matrix.transpose_apply] at hswap
      linear_combination -hswap
    · intro h' i j s t
      simp only [coe_transposeGL, Matrix.transpose_apply]
      have hswap := h' s t i j
      linear_combination -hswap
  tfae_finish

/-- Membership criterion for `autMatrixSubgroup q` without transposition: for multiplicatively
antisymmetric `q` over a field `k`, `m ∈ autMatrixSubgroup q` if and only if
`(q i j - q s t) * m.val i s * m.val j t = 0` for all `i, j, s, t : Fin n`. -/
theorem mem_autMatrixSubgroup_iff {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) (m : GL (Fin n) k) :
    m ∈ autMatrixSubgroup q ↔
      ∀ i j s t : Fin n, (q i j - q s t) * m.val i s * m.val j t = 0 :=
  (mem_autMatrixSubgroup_tfae hq m).out 2 3

/-- Transpose invariance of $M(\mathcal{O}_{\mathbf{q}}(k^n))$: for multiplicatively
antisymmetric `q` over a field `k`, `transposeGL m ∈ autMatrixSubgroup q` if and only if
`m ∈ autMatrixSubgroup q`. -/
theorem transposeGL_mem_autMatrixSubgroup_iff_mem {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) (m : GL (Fin n) k) :
    transposeGL m ∈ autMatrixSubgroup q ↔ m ∈ autMatrixSubgroup q :=
  (mem_autMatrixSubgroup_tfae hq m).out 1 2

end Characterization

/-! ### 5. Connection with compatible permutations and skeleton sets -/

section CompatiblePermConnection

variable {n : ℕ} {k : Type*} [Field k]

/-- Every compatible permutation `π ∈ compatiblePermSubgroup q` yields a permutation matrix
`permMatrixGL k π` belonging to `autMatrixSubgroup q`. -/
theorem permMatrixGL_mem_autMatrixSubgroup {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ compatiblePermSubgroup q) :
    permMatrixGL k π ∈ autMatrixSubgroup q := by
  rw [mem_autMatrixSubgroup_iff hq]
  intro i j s t
  rw [show (permMatrixGL k π).val = permMatrix k π from coe_permMatrixGL π,
    permMatrix_apply, permMatrix_apply]
  by_cases his : i = π s
  · by_cases hjt : j = π t
    · subst his hjt
      rw [mem_compatiblePermSubgroup_iff.mp hπ s t, sub_self, zero_mul, zero_mul]
    · simp [hjt]
  · simp [his]

/-- Every skeleton permutation of a matrix `m ∈ autMatrixSubgroup q` is compatible with `q`. -/
theorem skeletonSet_subset_compatiblePermSubgroup {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) {m : GL (Fin n) k} (hm : m ∈ autMatrixSubgroup q) :
    skeletonSet m.val ⊆ (compatiblePermSubgroup q : Set (Equiv.Perm (Fin n))) := by
  intro π hπ
  rw [SetLike.mem_coe, mem_compatiblePermSubgroup_iff]
  intro i j
  have h0 := (mem_autMatrixSubgroup_iff hq m).mp hm (π i) (π j) i j
  have hpi : m.val (π i) i ≠ 0 := mem_skeletonSet_iff.mp hπ i
  have hpj : m.val (π j) j ≠ 0 := mem_skeletonSet_iff.mp hπ j
  have hsub : q (π i) (π j) - q i j = 0 := by
    by_contra hsub
    exact mul_ne_zero hsub (mul_ne_zero hpi hpj) (by rw [← mul_assoc]; exact h0)
  exact sub_eq_zero.mp hsub

end CompatiblePermConnection

end QuantumAffineSpace

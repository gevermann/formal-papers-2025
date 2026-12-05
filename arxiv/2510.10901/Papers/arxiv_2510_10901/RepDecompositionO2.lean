module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ghanem, "A Symmetric-Key Cryptosystem
   Based on the Burnside Ring of a Compact Lie Group", arXiv:2510.10901 (v1),
   https://arxiv.org/abs/2510.10901. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_10901/README.md.
-/

public import Papers.arxiv_2510_10901.BasicDegrees
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Determinant Representation, Root-Count Sign, and Rotation Generator for $O(2)$

This module develops foundational real $O(2)$-representation tools for the linear equivariant
degree formula `eq:degree_T` (`main.tex:383-414`):
- The 1-dimensional determinant representation `DetRepSpace` ($\mathcal{V}_- \simeq \mathbb{R}$)
  with $g \cdot v = \det(g) v$, its fixed-point dimensions, and `detBasicDegreeO2`;
- Determinant sign via strictly negative real roots `negRealRootCount` of the characteristic
  polynomial (`sign_det_eq_neg_one_pow_negRealRootCount`);
- The infinitesimal rotation generator `rotGenerator` on any finite-dimensional real orthogonal
  $O(2)$-representation $V$, together with its skew-symmetry (`rotGenerator_skew`), symmetry of
  $A^2$ (`isSymmetric_rotGenerator_sq`), $\kappa$-anticommutation (`kappa_smul_rotGenerator`),
  $SO(2)$-fixed kernel characterization (`mem_fixedSubmodule_SO2_iff_rotGenerator_eq_zero`), and
  commutation with $O(2)$-equivariant continuous linear maps
  (`continuousLinearMap_comm_rotGenerator`).
-/

public section

namespace Papers.arxiv_2510_10901

open Complex Metric Real Polynomial
open scoped RealInnerProductSpace

/-! ### The 1-dimensional determinant representation `DetRepSpace` -/

/-- Carrier of the 1-dimensional determinant representation
$\mathcal{V}_- \simeq \mathbb{R}$ of $O(2)$, where $g \cdot v = \det(g)\,v$. -/
@[expose] def DetRepSpace : Type := ℝ

/-- Interpret `v : DetRepSpace` as a real number. -/
@[expose] def DetRepSpace.toReal (v : DetRepSpace) : ℝ := v

/-- View a real number `r : ℝ` as an element of `DetRepSpace`. -/
@[expose] def DetRepSpace.ofReal (r : ℝ) : DetRepSpace := r

noncomputable instance : NormedAddCommGroup DetRepSpace :=
  inferInstanceAs (NormedAddCommGroup ℝ)

noncomputable instance : NormedSpace ℝ DetRepSpace :=
  inferInstanceAs (NormedSpace ℝ ℝ)

noncomputable instance : InnerProductSpace ℝ DetRepSpace :=
  inferInstanceAs (InnerProductSpace ℝ ℝ)

instance : FiniteDimensional ℝ DetRepSpace :=
  inferInstanceAs (FiniteDimensional ℝ ℝ)

noncomputable instance : DistribMulAction O2 DetRepSpace where
  smul g v := DetRepSpace.ofReal ((g : Matrix (Fin 2) (Fin 2) ℝ).det * v.toReal)
  one_smul v := by
    change DetRepSpace.ofReal (((1 : O2) : Matrix (Fin 2) (Fin 2) ℝ).det * v.toReal) = v
    rw [Matrix.UnitaryGroup.one_val, Matrix.det_one, one_mul]
    rfl
  mul_smul g h v := by
    change DetRepSpace.ofReal (((g * h : O2) : Matrix (Fin 2) (Fin 2) ℝ).det * v.toReal) =
      DetRepSpace.ofReal ((g : Matrix (Fin 2) (Fin 2) ℝ).det *
        ((h : Matrix (Fin 2) (Fin 2) ℝ).det * v.toReal))
    rw [Matrix.UnitaryGroup.mul_val, Matrix.det_mul, mul_assoc]
  smul_zero g := by
    change DetRepSpace.ofReal ((g : Matrix (Fin 2) (Fin 2) ℝ).det * (0 : ℝ)) = 0
    rw [mul_zero]
    rfl
  smul_add g u v := by
    change DetRepSpace.ofReal ((g : Matrix (Fin 2) (Fin 2) ℝ).det * (u.toReal + v.toReal)) =
      DetRepSpace.ofReal ((g : Matrix (Fin 2) (Fin 2) ℝ).det * u.toReal) +
        DetRepSpace.ofReal ((g : Matrix (Fin 2) (Fin 2) ℝ).det * v.toReal)
    rw [mul_add]
    rfl

instance : SMulCommClass O2 ℝ DetRepSpace where
  smul_comm g r v := by
    change DetRepSpace.ofReal ((g : Matrix (Fin 2) (Fin 2) ℝ).det * (r * v.toReal)) =
      DetRepSpace.ofReal (r * ((g : Matrix (Fin 2) (Fin 2) ℝ).det * v.toReal))
    ring_nf

instance : ContinuousConstSMul O2 DetRepSpace where
  continuous_const_smul g :=
    (continuous_const : Continuous fun _ : DetRepSpace ↦
      (g : Matrix (Fin 2) (Fin 2) ℝ).det).mul
      (continuous_id : Continuous fun v : DetRepSpace ↦ v.toReal)

instance : ContinuousSMul O2 DetRepSpace where
  continuous_smul :=
    have hdet : Continuous fun p : O2 × DetRepSpace ↦
        (p.1 : Matrix (Fin 2) (Fin 2) ℝ).det :=
      (Continuous.matrix_det continuous_id).comp
        (continuous_subtype_val.comp continuous_fst)
    have hval : Continuous fun p : O2 × DetRepSpace ↦ p.2.toReal := continuous_snd
    hdet.mul hval

@[simp]
theorem detRepSpace_smul_toReal (g : O2) (v : DetRepSpace) :
    (g • v).toReal = (g : Matrix (Fin 2) (Fin 2) ℝ).det * v.toReal := rfl

@[simp]
theorem detRepSpace_rotHom_smul (z : Circle) (v : DetRepSpace) :
    rotHom z • v = v := by
  change DetRepSpace.ofReal ((rotHom z : Matrix (Fin 2) (Fin 2) ℝ).det * v.toReal) = v
  rw [mem_SO2_iff.mp (rotHom_mem_SO2 z), one_mul]
  rfl

@[simp]
theorem detRepSpace_kappa_smul (v : DetRepSpace) :
    kappa • v = -v := by
  change DetRepSpace.ofReal ((kappa : Matrix (Fin 2) (Fin 2) ℝ).det * v.toReal) = -v
  rw [kappa_det, neg_one_mul]
  rfl

/-- `DetRepSpace` is an orthogonal $O(2)$-representation (`‖g • v‖ = ‖v‖`). -/
theorem detRepSpace_orthogonal (g : O2) (v : DetRepSpace) : ‖g • v‖ = ‖v‖ := by
  change ‖(g : Matrix (Fin 2) (Fin 2) ℝ).det * v.toReal‖ = ‖v.toReal‖
  rw [norm_mul]
  rcases det_o2_eq_one_or_neg_one g with h | h <;> simp [h]

/-- Fixed-point subspace of `DetRepSpace` under all of `O2` has $\mathbb{R}$-dimension `0`. -/
@[simp]
theorem finrank_fixedSubmodule_detRepSpace_top :
    Module.finrank ℝ (Dynamics.fixedSubmodule ℝ (⊤ : Subgroup O2) DetRepSpace) = 0 := by
  have hbot : Dynamics.fixedSubmodule ℝ (⊤ : Subgroup O2) DetRepSpace = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    have hkap := hv kappa (Subgroup.mem_top _)
    rw [detRepSpace_kappa_smul] at hkap
    have h0 : v.toReal = 0 := by
      have : -v.toReal = v.toReal := congrArg DetRepSpace.toReal hkap
      linarith
    exact h0
  rw [hbot, finrank_bot]

/-- Fixed-point subspace of `DetRepSpace` under `SO2` has $\mathbb{R}$-dimension `1`. -/
@[simp]
theorem finrank_fixedSubmodule_detRepSpace_SO2 :
    Module.finrank ℝ (Dynamics.fixedSubmodule ℝ SO2 DetRepSpace) = 1 := by
  have htop : Dynamics.fixedSubmodule ℝ SO2 DetRepSpace = ⊤ := by
    rw [eq_top_iff]
    intro v _ g hg
    change DetRepSpace.ofReal ((g : Matrix (Fin 2) (Fin 2) ℝ).det * v.toReal) = v
    rw [mem_SO2_iff.mp hg, one_mul]
    rfl
  rw [htop, finrank_top]
  exact Module.finrank_self ℝ

/-- Fixed-point subspace of `DetRepSpace` under `dihedralSubgroupO2 k` has
$\mathbb{R}$-dimension `0`. -/
@[simp]
theorem finrank_fixedSubmodule_detRepSpace_dihedral (k : ℕ+) :
    Module.finrank ℝ (Dynamics.fixedSubmodule ℝ (dihedralSubgroupO2 k) DetRepSpace) = 0 := by
  have hbot : Dynamics.fixedSubmodule ℝ (dihedralSubgroupO2 k) DetRepSpace = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    have hkap := hv kappa (kappa_mem_dihedralSubgroupO2 k)
    rw [detRepSpace_kappa_smul] at hkap
    have h0 : v.toReal = 0 := by
      have : -v.toReal = v.toReal := congrArg DetRepSpace.toReal hkap
      linarith
    exact h0
  rw [hbot, finrank_bot]

/-- The basic degree $\deg_{\mathcal{V}_-} = (O(2)) - (SO(2)) \in A(O(2))$ of the
1-dimensional determinant representation `DetRepSpace`. -/
@[expose] noncomputable def detBasicDegreeO2 : BurnsideRingO2 := basisO2 - basisSO2

/-- Unfolding lemma for `detBasicDegreeO2`. -/
theorem detBasicDegreeO2_def : detBasicDegreeO2 = basisO2 - basisSO2 := rfl

/-- `detBasicDegreeO2` is an involution in $A(O(2))$. -/
@[simp]
theorem detBasicDegreeO2_mul_self : detBasicDegreeO2 * detBasicDegreeO2 = basisO2 := by
  rw [detBasicDegreeO2_def, sub_mul, mul_sub, mul_sub, basisO2_mul_basisO2, basisO2_mul_basisSO2,
    basisSO2_mul_basisO2, basisSO2_mul_basisSO2]
  module

/-- Mark of `detBasicDegreeO2` at `(O(2))`:
$\Phi_{O(2)}(\deg_{\mathcal{V}_-}) = (-1)^{\dim_{\mathbb{R}} \mathcal{V}_-^{O(2)}} = 1$. -/
theorem markO2_detBasicDegreeO2_top :
    markO2 (OrbitType.mk ⊤) detBasicDegreeO2 =
      (-1 : ℤ) ^ Module.finrank ℝ (Dynamics.fixedSubmodule ℝ (⊤ : Subgroup O2) DetRepSpace) := by
  rw [detBasicDegreeO2_def, map_sub, markO2_basisO2, markO2_top_basisSO2, sub_zero,
    finrank_fixedSubmodule_detRepSpace_top, pow_zero]

/-- Mark of `detBasicDegreeO2` at `(SO(2))`:
$\Phi_{SO(2)}(\deg_{\mathcal{V}_-}) = (-1)^{\dim_{\mathbb{R}} \mathcal{V}_-^{SO(2)}} = -1$. -/
theorem markO2_detBasicDegreeO2_SO2 :
    markO2 (OrbitType.mk SO2) detBasicDegreeO2 =
      (-1 : ℤ) ^ Module.finrank ℝ (Dynamics.fixedSubmodule ℝ SO2 DetRepSpace) := by
  rw [detBasicDegreeO2_def, map_sub, markO2_basisO2, markO2_SO2_basisSO2,
    finrank_fixedSubmodule_detRepSpace_SO2]
  norm_num

/-- Mark of `detBasicDegreeO2` at `(D_k)`:
$\Phi_{D_k}(\deg_{\mathcal{V}_-}) = (-1)^{\dim_{\mathbb{R}} \mathcal{V}_-^{D_k}} = 1$. -/
theorem markO2_detBasicDegreeO2_dihedral (k : ℕ+) :
    markO2 (OrbitType.mk (dihedralSubgroupO2 k)) detBasicDegreeO2 =
      (-1 : ℤ) ^
        Module.finrank ℝ (Dynamics.fixedSubmodule ℝ (dihedralSubgroupO2 k) DetRepSpace) := by
  rw [detBasicDegreeO2_def, map_sub, markO2_basisO2, markO2_dihedral_basisSO2, sub_zero,
    finrank_fixedSubmodule_detRepSpace_dihedral, pow_zero]

/-! ### Determinant sign via negative real roots of the characteristic polynomial -/

/-- Number of strictly negative real roots of `p : ℝ[X]`, counted with algebraic
multiplicity. -/
@[expose] noncomputable def negRealRootCount (p : ℝ[X]) : ℕ := by
  classical
  exact (p.roots.filter (· < 0)).card

/-- Unfolding lemma for `negRealRootCount`. -/
theorem negRealRootCount_def (p : ℝ[X]) :
    negRealRootCount p =
      @Multiset.card ℝ (@Multiset.filter ℝ (· < 0) (fun x ↦ Classical.propDecidable (x < 0))
        p.roots) := rfl

@[simp]
theorem negRealRootCount_one : negRealRootCount (1 : ℝ[X]) = 0 := by
  classical
  simp [negRealRootCount]

@[simp]
theorem negRealRootCount_X_sub_C (r : ℝ) :
    negRealRootCount (X - C r) = if r < 0 then 1 else 0 := by
  classical
  simp only [negRealRootCount, Polynomial.roots_X_sub_C, Multiset.filter_singleton]
  split_ifs <;> simp

theorem negRealRootCount_mul {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    negRealRootCount (p * q) = negRealRootCount p + negRealRootCount q := by
  classical
  simp [negRealRootCount, Polynomial.roots_mul (mul_ne_zero hp hq)]

private lemma sign_mul_real (a b : ℝ) :
    (SignType.sign (a * b) : ℤ) = (SignType.sign a : ℤ) * (SignType.sign b : ℤ) := by
  rcases lt_trichotomy a 0 with ha | ha0 | ha <;>
    rcases lt_trichotomy b 0 with hb | hb0 | hb
  · simp [ha, hb, mul_pos_of_neg_of_neg]
  · subst hb0; simp
  · simp [ha, hb, mul_neg_of_neg_of_pos]
  · subst ha0; simp
  · subst ha0; subst hb0; simp
  · subst ha0; simp
  · simp [ha, hb, mul_neg_of_pos_of_neg]
  · subst hb0; simp
  · simp [ha, hb]

private lemma sign_neg_one_pow_natDegree_mul_eval_zero {q : ℝ[X]}
    (hq : q.Monic) (heval : q.eval 0 ≠ 0) :
    (SignType.sign ((-1 : ℝ) ^ q.natDegree * q.eval 0) : ℤ) =
      (-1 : ℤ) ^ negRealRootCount q := by
  suffices h : ∀ d : ℕ, ∀ p : ℝ[X], p.natDegree = d → p.Monic → p.eval 0 ≠ 0 →
      (SignType.sign ((-1 : ℝ) ^ p.natDegree * p.eval 0) : ℤ) =
        (-1 : ℤ) ^ negRealRootCount p from
    h q.natDegree q rfl hq heval
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro p hdeg hp hevalp
    by_cases hd0 : d = 0
    · subst hd0
      have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp hdeg
      subst hp1
      simp
    · by_cases hroot : ∃ r : ℝ, p.IsRoot r
      · rcases hroot with ⟨r, hr⟩
        have hlin : (X - C r) ∣ p := Polynomial.dvd_iff_isRoot.mpr hr
        rcases hlin with ⟨p₁, rfl⟩
        have hp₁_monic : p₁.Monic := (Polynomial.monic_X_sub_C r).of_mul_monic_left hp
        have hp₁_ne : p₁ ≠ 0 := hp₁_monic.ne_zero
        have hlin_ne : (X - C r : ℝ[X]) ≠ 0 := (Polynomial.monic_X_sub_C r).ne_zero
        have hdeg_eq : p₁.natDegree + 1 = d := by
          rw [← hdeg, Polynomial.natDegree_mul hlin_ne hp₁_ne, Polynomial.natDegree_X_sub_C,
            add_comm]
        have heval_mul : (-r) * p₁.eval 0 ≠ 0 := by
          simpa [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C] using hevalp
        have hr0 : r ≠ 0 := fun h ↦ heval_mul (by simp [h])
        have hevalp₁ : p₁.eval 0 ≠ 0 := fun h ↦ heval_mul (by simp [h])
        have hih := ih p₁.natDegree (by omega) p₁ rfl hp₁_monic hevalp₁
        have hsign_prod :
            (-1 : ℝ) ^ ((X - C r) * p₁).natDegree * ((X - C r) * p₁).eval 0 =
              r * ((-1 : ℝ) ^ p₁.natDegree * p₁.eval 0) := by
          rw [Polynomial.natDegree_mul hlin_ne hp₁_ne, Polynomial.natDegree_X_sub_C, add_comm,
            pow_succ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, zero_sub]
          ring
        have hr_sign : (SignType.sign r : ℤ) = (-1 : ℤ) ^ negRealRootCount (X - C r) := by
          rw [negRealRootCount_X_sub_C]
          rcases lt_or_gt_of_ne hr0 with hlt | hgt
          · simp [hlt]
          · have hnot : ¬ r < 0 := not_lt.mpr hgt.le
            simp [hgt, hnot]
        rw [hsign_prod, sign_mul_real, hr_sign, hih, negRealRootCount_mul hlin_ne hp₁_ne, pow_add]
      · have hdeg_pos : 0 < p.natDegree := by omega
        let pℂ : ℂ[X] := p.map (algebraMap ℝ ℂ)
        have hpℂ_monic : pℂ.Monic := hp.map (algebraMap ℝ ℂ)
        have hpℂ_deg : pℂ.natDegree = p.natDegree :=
          hp.natDegree_map (algebraMap ℝ ℂ)
        have hpℂ_deg_pos : 0 < pℂ.degree := by
          rw [Polynomial.degree_eq_natDegree hpℂ_monic.ne_zero, hpℂ_deg]
          exact_mod_cast hdeg_pos
        obtain ⟨z, hz⟩ := IsAlgClosed.exists_root pℂ hpℂ_deg_pos.ne'
        have hzim : z.im ≠ 0 := by
          intro him
          apply hroot
          refine ⟨z.re, ?_⟩
          have hz_eq : z = algebraMap ℝ ℂ z.re := Complex.ext rfl him
          have heval0 : ((p.eval z.re : ℝ) : ℂ) = 0 := by
            change algebraMap ℝ ℂ (p.eval z.re) = 0
            rw [← Polynomial.eval₂_hom (algebraMap ℝ ℂ) z.re, ← Polynomial.eval_map, ← hz_eq]
            exact hz
          exact Complex.ofReal_injective heval0
        have hz_conj_ne : star z ≠ z := by
          intro h
          have him_eq := congrArg Complex.im h
          simp only [RCLike.star_def, Complex.conj_im] at him_eq
          exact hzim (by linarith)
        have hconj_root : pℂ.IsRoot (star z) := by
          change Polynomial.eval (star z) (p.map (algebraMap ℝ ℂ)) = 0
          have h1 : Polynomial.eval (star z) (p.map (algebraMap ℝ ℂ)) =
              star (Polynomial.eval z (p.map (algebraMap ℝ ℂ))) := by
            have hconj := Polynomial.aeval_conj p z
            simpa [Polynomial.aeval_def, Polynomial.eval_map] using hconj
          rw [h1, show Polynomial.eval z (p.map (algebraMap ℝ ℂ)) = 0 from hz, star_zero]
        have hdvd_z : (X - C z) ∣ pℂ := Polynomial.dvd_iff_isRoot.mpr hz
        rcases hdvd_z with ⟨qℂ, hqℂ⟩
        have hqℂ_root : qℂ.IsRoot (star z) := by
          have h0 : pℂ.eval (star z) = 0 := hconj_root
          rw [hqℂ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, mul_eq_zero] at h0
          exact h0.resolve_left (sub_ne_zero.mpr hz_conj_ne)
        have hdvd_conj : (X - C (star z)) ∣ qℂ := Polynomial.dvd_iff_isRoot.mpr hqℂ_root
        rcases hdvd_conj with ⟨rℂ, hrℂ⟩
        let Q : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z)
        have hQ_monic : Q.Monic := by
          have hdeg_lt : (-C (2 * z.re) * X +
            C (Complex.normSq z)).degree < (X ^ 2 : ℝ[X]).degree := by
            compute_degree!
          simpa [Q, sub_eq_add_neg, add_assoc] using
            (Polynomial.monic_X_pow 2).add_of_left hdeg_lt
        have hQ_map : Q.map (algebraMap ℝ ℂ) = (X - C z) * (X - C (star z)) := by
          have hsum : (algebraMap ℝ ℂ) (2 * z.re) = z + star z := by
            apply Complex.ext <;> simp [two_mul]
          have hmul : (algebraMap ℝ ℂ) (Complex.normSq z) = z * star z := by
            apply Complex.ext <;> simp [Complex.normSq_apply]; ring
          rw [show Q = X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z) from rfl]
          simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
            Polynomial.map_X, Polynomial.map_mul, Polynomial.map_C]
          rw [hsum, hmul, map_add, map_mul]
          ring
        have hdvd_Qℂ : Q.map (algebraMap ℝ ℂ) ∣ pℂ :=
          ⟨rℂ, by rw [hqℂ, hrℂ, hQ_map]; ring⟩
        have hmod_map : (p %ₘ Q).map (algebraMap ℝ ℂ) = 0 := by
          rw [Polynomial.map_modByMonic (algebraMap ℝ ℂ) hQ_monic]
          exact (Polynomial.modByMonic_eq_zero_iff_dvd (hQ_monic.map _)).mpr hdvd_Qℂ
        have hmod0 : p %ₘ Q = 0 :=
          Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
            (by simpa using hmod_map)
        have hQdvd : Q ∣ p := (Polynomial.modByMonic_eq_zero_iff_dvd hQ_monic).mp hmod0
        rcases hQdvd with ⟨p₁, rfl⟩
        have hp₁_monic : p₁.Monic := hQ_monic.of_mul_monic_left hp
        have hp₁_ne : p₁ ≠ 0 := hp₁_monic.ne_zero
        have hQ_ne : Q ≠ 0 := hQ_monic.ne_zero
        have hQ_deg : Q.natDegree = 2 := by
          have hdeg_map := hQ_monic.natDegree_map (algebraMap ℝ ℂ)
          rw [hQ_map, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C z).ne_zero
            (Polynomial.monic_X_sub_C (star z)).ne_zero, Polynomial.natDegree_X_sub_C,
            Polynomial.natDegree_X_sub_C] at hdeg_map
          omega
        have hdeg_eq : p₁.natDegree + 2 = d := by
          rw [← hdeg, Polynomial.natDegree_mul hQ_ne hp₁_ne, hQ_deg, add_comm]
        have hQ_eval0 : Q.eval 0 = Complex.normSq z := by
          simp [Q]
        have hz_ne0 : z ≠ 0 := fun h ↦ hzim (by simp [h])
        have hnormSq_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz_ne0
        have hevalp₁ : p₁.eval 0 ≠ 0 := by
          intro h0
          apply hevalp
          simp [Polynomial.eval_mul, h0]
        have hQ_no_roots : negRealRootCount Q = 0 := by
          classical
          rw [negRealRootCount, Multiset.card_eq_zero, Multiset.filter_eq_nil]
          intro r hr
          exfalso
          apply hroot
          refine ⟨r, ?_⟩
          have hQr : Q.IsRoot r := (Polynomial.mem_roots hQ_ne).mp hr
          change (Q * p₁).eval r = 0
          rw [Polynomial.eval_mul, show Q.eval r = 0 from hQr, zero_mul]
        have hih := ih p₁.natDegree (by omega) p₁ rfl hp₁_monic hevalp₁
        have hsign_prod :
            (-1 : ℝ) ^ (Q * p₁).natDegree * (Q * p₁).eval 0 =
              Complex.normSq z * ((-1 : ℝ) ^ p₁.natDegree * p₁.eval 0) := by
          rw [Polynomial.natDegree_mul hQ_ne hp₁_ne, hQ_deg, add_comm, pow_add,
            Polynomial.eval_mul, hQ_eval0]
          norm_num
          ring
        rw [hsign_prod, sign_mul_real, sign_pos hnormSq_pos, SignType.coe_one, one_mul,
          hih, negRealRootCount_mul hQ_ne hp₁_ne, hQ_no_roots, zero_add]

/-- Sign of the determinant of an invertible real linear endomorphism equals
$(-1)^{\mu_-(M)}$, where $\mu_-(M)$ is the sum of algebraic multiplicities of strictly
negative real roots of `M.charpoly` (`main.tex:387-395`). -/
theorem sign_det_eq_neg_one_pow_negRealRootCount
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {M : W →ₗ[ℝ] W} (hdet : M.det ≠ 0) :
    (SignType.sign M.det : ℤ) = (-1 : ℤ) ^ negRealRootCount M.charpoly := by
  classical
  let b := Module.Basis.ofVectorSpace ℝ W
  let A := LinearMap.toMatrix b b M
  have hchar : M.charpoly = A.charpoly := (LinearMap.charpoly_toMatrix M b).symm
  have hdet_eq : M.det = A.det := (LinearMap.det_toMatrix b M).symm
  have heval0 : M.charpoly.eval 0 = (-1 : ℝ) ^ Module.finrank ℝ W * M.det := by
    rw [hchar, Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg, hdet_eq]
    have hcard : Fintype.card (Module.Basis.ofVectorSpaceIndex ℝ W) = Module.finrank ℝ W := by
      rw [← Module.finrank_eq_card_basis b]
    rw [hcard]
  have heval0_ne : M.charpoly.eval 0 ≠ 0 := by
    rw [heval0]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hdet
  have hmain := sign_neg_one_pow_natDegree_mul_eval_zero M.charpoly_monic heval0_ne
  have hdeg : M.charpoly.natDegree = Module.finrank ℝ W := LinearMap.charpoly_natDegree M
  have hsimp : (-1 : ℝ) ^ M.charpoly.natDegree * M.charpoly.eval 0 = M.det := by
    rw [hdeg, heval0, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  rwa [hsimp] at hmain

/-- Determinant sign formula specialized to a real linear equivalence `e : W ≃ₗ[ℝ] W`. -/
theorem sign_det_linearEquiv_eq_neg_one_pow_negRealRootCount
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (e : W ≃ₗ[ℝ] W) :
    (SignType.sign e.toLinearMap.det : ℤ) = (-1 : ℤ) ^ negRealRootCount e.toLinearMap.charpoly := by
  have hdet : e.toLinearMap.det ≠ 0 := by
    intro h0
    have hmul : (e.toLinearMap ∘ₗ e.symm.toLinearMap).det = 1 := by simp
    rw [LinearMap.det_comp, h0, zero_mul] at hmul
    norm_num at hmul
  exact sign_det_eq_neg_one_pow_negRealRootCount hdet

/-! ### Infinitesimal rotation generator `rotGenerator` on orthogonal $O(2)$-representations -/

section RotGenerator

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [DistribMulAction O2 V] [SMulCommClass O2 ℝ V]

/-- Linear operator induced by the reflection $\kappa = \mathrm{diag}(1, -1) \in O(2)$. -/
@[expose] noncomputable def kappaLM : V →ₗ[ℝ] V where
  toFun v := kappa • v
  map_add' u v := smul_add kappa u v
  map_smul' r v := smul_comm kappa r v

@[simp]
theorem kappaLM_apply (v : V) : kappaLM V v = kappa • v := rfl

@[simp]
theorem kappaLM_sq : kappaLM V ^ 2 = LinearMap.id := by
  ext v
  simp [sq, ← mul_smul, kappa_mul_self]

/-- Continuous linear operator induced by $\kappa \in O(2)$. -/
@[expose] noncomputable def kappaCLM [FiniteDimensional ℝ V] : V →L[ℝ] V :=
  (kappaLM V).toContinuousLinearMap

@[simp]
theorem kappaCLM_apply [FiniteDimensional ℝ V] (v : V) : kappaCLM V v = kappa • v := rfl

/-- Linear operator `v ↦ rotHom (Circle.exp t) • v` for $t \in \mathbb{R}$. -/
@[expose] noncomputable def rotExpLM (t : ℝ) : V →ₗ[ℝ] V where
  toFun v := rotHom (Circle.exp t) • v
  map_add' u v := smul_add _ u v
  map_smul' r v := smul_comm _ r v

@[simp]
theorem rotExpLM_apply (t : ℝ) (v : V) :
    rotExpLM V t v = rotHom (Circle.exp t) • v := rfl

@[simp]
theorem rotExpLM_zero : rotExpLM V 0 = LinearMap.id := by
  ext v
  simp

theorem rotExpLM_add (s t : ℝ) :
    rotExpLM V (s + t) = rotExpLM V s ∘ₗ rotExpLM V t := by
  ext v
  simp only [LinearMap.comp_apply, rotExpLM_apply, ← mul_smul, ← map_mul, Circle.exp_add]

/-- Continuous linear operator `v ↦ rotHom (Circle.exp t) • v`. -/
@[expose] noncomputable def rotExpCLM [FiniteDimensional ℝ V] (t : ℝ) : V →L[ℝ] V :=
  (rotExpLM V t).toContinuousLinearMap

@[simp]
theorem rotExpCLM_apply [FiniteDimensional ℝ V] (t : ℝ) (v : V) :
    rotExpCLM V t v = rotHom (Circle.exp t) • v := rfl

variable [ContinuousSMul O2 V]

private lemma continuous_rotExp_smul (v : V) :
    Continuous (fun t : ℝ ↦ rotExpLM V t v) := by
  change Continuous (fun t : ℝ ↦ rotHom (Circle.exp t) • v)
  exact continuous_smul.comp
    ((continuous_rotHom.comp Circle.exp.continuous).prodMk continuous_const)

private lemma intervalIntegrable_rotExp_smul (v : V) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ rotExpLM V t v) MeasureTheory.volume a b :=
  (continuous_rotExp_smul V v).intervalIntegrable a b

private noncomputable def rotAvgLM (h : ℝ) : V →ₗ[ℝ] V where
  toFun v := ∫ t in (0 : ℝ)..h, rotExpLM V t v
  map_add' u v := by
    simp only [map_add]
    exact intervalIntegral.integral_add
      (intervalIntegrable_rotExp_smul V u 0 h) (intervalIntegrable_rotExp_smul V v 0 h)
  map_smul' r v := by
    simp only [RingHom.id_apply]
    change (∫ t in (0 : ℝ)..h, rotExpLM V t (r • v)) = r • ∫ t in (0 : ℝ)..h, rotExpLM V t v
    simp only [map_smul]
    exact intervalIntegral.integral_smul r (fun t ↦ rotExpLM V t v)

private lemma rotAvgLM_apply (h : ℝ) (v : V) :
    rotAvgLM V h v = ∫ t in (0 : ℝ)..h, rotExpLM V t v := rfl

variable [FiniteDimensional ℝ V]

private lemma exists_pos_injective_rotAvgLM :
    ∃ h : ℝ, 0 < h ∧ Function.Injective (rotAvgLM V h) := by
  by_cases hn0 : Module.finrank ℝ V = 0
  · refine ⟨1, one_pos, ?_⟩
    have : Subsingleton V := Module.finrank_zero_iff.mp hn0
    intro u v _
    exact Subsingleton.elim u v
  · have hn_pos : 0 < Module.finrank ℝ V := Nat.pos_of_ne_zero hn0
    let n : ℕ := Module.finrank ℝ V
    let b : OrthonormalBasis (Fin n) ℝ V := stdOrthonormalBasis ℝ V
    let ε : ℝ := 1 / (2 * (n : ℝ))
    have hε_pos : 0 < ε := by positivity
    have hdelta : ∀ i : Fin n, ∃ δ : ℝ, 0 < δ ∧
        ∀ t : ℝ, |t| < δ → ‖rotExpLM V t (b i) - b i‖ ≤ ε := by
      intro i
      have hcont : ContinuousAt (fun t : ℝ ↦ rotExpLM V t (b i)) 0 :=
        (continuous_rotExp_smul V (b i)).continuousAt
      rw [Metric.continuousAt_iff] at hcont
      obtain ⟨δ, hδ_pos, hδ⟩ := hcont ε hε_pos
      refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
      have hd : dist (rotExpLM V t (b i)) (rotExpLM V 0 (b i)) < ε := by
        apply hδ
        simpa [Real.dist_eq] using ht
      rw [rotExpLM_zero, LinearMap.id_apply, dist_eq_norm] at hd
      exact hd.le
    choose δ hδ_pos hδ_bound using hdelta
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      exact ⟨⟨0, hn_pos⟩⟩
    let δmin : ℝ := Finset.univ.inf' hne δ
    have hδmin_pos : 0 < δmin := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact hδ_pos i
    let h : ℝ := δmin / 2
    have hh_pos : 0 < h := by positivity
    refine ⟨h, hh_pos, ?_⟩
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hbasis_bound : ∀ i : Fin n, ‖rotAvgLM V h (b i) - h • b i‖ ≤ h * ε := by
      intro i
      have hsub : rotAvgLM V h (b i) - h • b i =
          ∫ t in (0 : ℝ)..h, (rotExpLM V t (b i) - b i) := by
        have hc : (∫ _t in (0 : ℝ)..h, b i) = h • b i := by simp
        rw [rotAvgLM_apply, ← hc, ← intervalIntegral.integral_sub
          (intervalIntegrable_rotExp_smul V (b i) 0 h) intervalIntegrable_const]
      rw [hsub]
      have hle : ∀ t ∈ Set.Icc (0 : ℝ) h, ‖rotExpLM V t (b i) - b i‖ ≤ ε := by
        intro t ht
        apply hδ_bound i
        have hlt_min : δmin ≤ δ i := Finset.inf'_le δ (Finset.mem_univ i)
        have ht_abs : |t| ≤ δmin / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
        linarith
      have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t ↦
        rotExpLM V t (b i) - b i) (a := (0 : ℝ)) (b := h) (C := ε)
        (fun t ht ↦ by
          rw [Set.uIoc_of_le hh_pos.le] at ht
          exact hle t ⟨ht.1.le, ht.2⟩)
      simpa [abs_of_pos hh_pos, mul_comm] using hnorm_le
    have hrepr : v = ∑ i : Fin n, ⟪b i, v⟫ • b i := (b.sum_repr' v).symm
    have hdiff_v : rotAvgLM V h v - h • v =
        ∑ i : Fin n, ⟪b i, v⟫ • (rotAvgLM V h (b i) - h • b i) := by
      conv_lhs => rw [hrepr]
      rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_comm h ⟪b i, v⟫ (b i), smul_sub]
    have hnorm_diff : ‖rotAvgLM V h v - h • v‖ ≤ (h / 2) * ‖v‖ := by
      rw [hdiff_v]
      calc
        ‖∑ i : Fin n, ⟪b i, v⟫ • (rotAvgLM V h (b i) - h • b i)‖
            ≤ ∑ i : Fin n, ‖⟪b i, v⟫ • (rotAvgLM V h (b i) - h • b i)‖ :=
              norm_sum_le _ _
        _ = ∑ i : Fin n, |⟪b i, v⟫| * ‖rotAvgLM V h (b i) - h • b i‖ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ _i : Fin n, ‖v‖ * (h * ε) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              refine mul_le_mul ?_ (hbasis_bound i) (norm_nonneg _) (norm_nonneg _)
              have hle := norm_inner_le_norm (𝕜 := ℝ) (b i) v
              rw [Real.norm_eq_abs, b.orthonormal.norm_eq_one i, one_mul] at hle
              exact hle
        _ = (n : ℝ) * (‖v‖ * (h * ε)) := by simp
        _ = (h / 2) * ‖v‖ := by
              have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
              dsimp [ε]
              field_simp
    have hhv : h * ‖v‖ ≤ ‖rotAvgLM V h v‖ + ‖rotAvgLM V h v - h • v‖ := by
      have htri := norm_le_norm_sub_add (h • v) (rotAvgLM V h v)
      rw [norm_smul, Real.norm_of_nonneg hh_pos.le, norm_sub_rev] at htri
      linarith
    have hv_norm0 : ‖v‖ = 0 := by
      have hhv' : h * ‖v‖ ≤ 0 + (h / 2) * ‖v‖ := by
        linarith [hhv, hnorm_diff, show ‖rotAvgLM V h v‖ = 0 by rw [hv, norm_zero]]
      nlinarith [norm_nonneg v]
    exact norm_eq_zero.mp hv_norm0

private noncomputable def rotAvgStep : ℝ :=
  Classical.choose (exists_pos_injective_rotAvgLM V)

private lemma rotAvgStep_pos : 0 < rotAvgStep V :=
  (Classical.choose_spec (exists_pos_injective_rotAvgLM V)).1

private lemma rotAvgStep_injective : Function.Injective (rotAvgLM V (rotAvgStep V)) :=
  (Classical.choose_spec (exists_pos_injective_rotAvgLM V)).2

private noncomputable def rotAvgEquiv : V ≃ₗ[ℝ] V :=
  LinearEquiv.ofBijective (rotAvgLM V (rotAvgStep V))
    ⟨rotAvgStep_injective V,
      (LinearMap.injective_iff_surjective).mp (rotAvgStep_injective V)⟩

/-- Infinitesimal generator $A = \left.\frac{d}{dt}\right|_{t=0} \mathrm{rot}(e^{it})$ of the
$SO(2)$-action on a finite-dimensional real orthogonal $O(2)$-representation $V$. -/
noncomputable def rotGenerator : V →ₗ[ℝ] V :=
  (rotExpLM V (rotAvgStep V) - LinearMap.id) ∘ₗ (rotAvgEquiv V).symm.toLinearMap

/-- Continuous linear map version of `rotGenerator V`. -/
noncomputable def rotGeneratorCLM : V →L[ℝ] V :=
  (rotGenerator V).toContinuousLinearMap

private lemma rotExpLM_comp_rotAvgLM (s h : ℝ) :
    rotExpLM V s ∘ₗ rotAvgLM V h = rotAvgLM V h ∘ₗ rotExpLM V s := by
  ext v
  simp only [LinearMap.comp_apply, rotAvgLM_apply]
  change rotExpCLM V s (∫ t in (0 : ℝ)..h, rotExpLM V t v) =
    ∫ t in (0 : ℝ)..h, rotExpLM V t (rotExpLM V s v)
  rw [← (rotExpCLM V s).intervalIntegral_comp_comm (intervalIntegrable_rotExp_smul V v 0 h)]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t _ ↦ ?_)
  change rotExpLM V s (rotExpLM V t v) = rotExpLM V t (rotExpLM V s v)
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← rotExpLM_add, ← rotExpLM_add, add_comm]

/-- Derivative of the $SO(2)$-orbit $s \mapsto \mathrm{rot}(e^{is}) \cdot v$ at $t \in \mathbb{R}$
equals $\mathrm{rot}(e^{it}) \cdot (A v)$. -/
theorem hasDerivAt_rotExp_smul (v : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ rotHom (Circle.exp s) • v)
      (rotHom (Circle.exp t) • rotGenerator V v) t := by
  let h := rotAvgStep V
  let w : V := (rotAvgEquiv V).symm v
  have hw : rotAvgLM V h w = v := (rotAvgEquiv V).apply_symm_apply v
  have hfun : (fun s : ℝ ↦ rotHom (Circle.exp s) • v) =
      fun s : ℝ ↦ (∫ u in (0 : ℝ)..(s + h), rotExpLM V u w) -
        (∫ u in (0 : ℝ)..s, rotExpLM V u w) := by
    ext s
    have h1 : rotHom (Circle.exp s) • v = rotExpLM V s (rotAvgLM V h w) := by
      rw [hw]; rfl
    have h2 : rotExpLM V s (rotAvgLM V h w) = rotAvgLM V h (rotExpLM V s w) := by
      rw [← LinearMap.comp_apply, rotExpLM_comp_rotAvgLM, LinearMap.comp_apply]
    have h3 : rotAvgLM V h (rotExpLM V s w) = ∫ u in (0 : ℝ)..h, rotExpLM V (u + s) w := by
      rw [rotAvgLM_apply]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u _ ↦ ?_)
      rw [rotExpLM_add, LinearMap.comp_apply]
    have h4 : (∫ u in (0 : ℝ)..h, rotExpLM V (u + s) w) =
        ∫ r in s..(s + h), rotExpLM V r w := by
      rw [intervalIntegral.integral_comp_add_right (fun r ↦ rotExpLM V r w) s, zero_add, add_comm]
    have h5 : (∫ r in s..(s + h), rotExpLM V r w) =
        (∫ r in (0 : ℝ)..(s + h), rotExpLM V r w) - ∫ r in (0 : ℝ)..s, rotExpLM V r w := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_rotExp_smul V w 0 s) (intervalIntegrable_rotExp_smul V w s (s + h))
      exact eq_sub_of_add_eq' hadj
    rw [h1, h2, h3, h4, h5]
  rw [hfun]
  have hd1 : HasDerivAt (fun s : ℝ ↦ ∫ r in (0 : ℝ)..(s + h), rotExpLM V r w)
      (rotExpLM V (t + h) w) t := by
    have hbase := intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_rotExp_smul V w 0 (t + h))
      ((continuous_rotExp_smul V w).stronglyMeasurableAtFilter _ _)
      (continuous_rotExp_smul V w).continuousAt
    have hcomp : HasDerivAt ((fun u ↦ ∫ r in (0 : ℝ)..u, rotExpLM V r w) ∘ fun s ↦ s + h)
        ((1 : ℝ) • rotExpLM V (t + h) w) t :=
      hbase.scomp t ((hasDerivAt_id t).add_const h)
    rw [one_smul] at hcomp
    exact hcomp
  have hd2 : HasDerivAt (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, rotExpLM V r w)
      (rotExpLM V t w) t :=
    intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_rotExp_smul V w 0 t)
      ((continuous_rotExp_smul V w).stronglyMeasurableAtFilter _ _)
      (continuous_rotExp_smul V w).continuousAt
  have hderiv_eq : rotExpLM V (t + h) w - rotExpLM V t w =
      rotHom (Circle.exp t) • rotGenerator V v := by
    rw [rotExpLM_add, LinearMap.comp_apply]
    change rotHom (Circle.exp t) • rotExpLM V h w - rotHom (Circle.exp t) • w =
      rotHom (Circle.exp t) • (rotExpLM V h w - w)
    rw [smul_sub]
  exact (hd1.sub hd2).congr_deriv (by rw [hderiv_eq])

/-- `rotHom (Circle.exp t)` commutes with `rotGenerator V`. -/
theorem rotExp_smul_comm_rotGenerator (t : ℝ) (v : V) :
    rotHom (Circle.exp t) • rotGenerator V v = rotGenerator V (rotHom (Circle.exp t) • v) := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ rotHom (Circle.exp s) • (rotHom (Circle.exp t) • v))
      (rotHom (Circle.exp 0) • rotGenerator V (rotHom (Circle.exp t) • v)) 0 :=
    hasDerivAt_rotExp_smul V (rotHom (Circle.exp t) • v) 0
  have hfun : (fun s : ℝ ↦ rotHom (Circle.exp s) • (rotHom (Circle.exp t) • v)) =
      fun s : ℝ ↦ rotHom (Circle.exp (t + s)) • v := by
    ext s
    rw [← mul_smul, ← map_mul, ← Circle.exp_add, add_comm]
  have hd2 : HasDerivAt (fun s : ℝ ↦ rotHom (Circle.exp (t + s)) • v)
      (rotHom (Circle.exp t) • rotGenerator V v) 0 := by
    have hbase := hasDerivAt_rotExp_smul V v (t + 0)
    have hcomp := hbase.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_add t)
    rw [add_zero, one_smul] at hcomp
    exact hcomp
  rw [← hfun] at hd2
  have heq := hd1.unique hd2
  simpa using heq.symm

/-- `rotGenerator V` is skew-symmetric with respect to the real inner product when the $O(2)$
action is orthogonal. -/
theorem rotGenerator_skew (horth : ∀ (g : O2) (w : V), ‖g • w‖ = ‖w‖) (u v : V) :
    ⟪rotGenerator V u, v⟫ = -⟪u, rotGenerator V v⟫ := by
  have hconst : (fun t : ℝ ↦ ⟪rotHom (Circle.exp t) • u, rotHom (Circle.exp t) • v⟫) =
      fun _ ↦ ⟪u, v⟫ := by
    ext t
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← smul_add, horth _ (u + v), horth _ u, horth _ v]
  have hd1 : HasDerivAt (fun t : ℝ ↦ ⟪rotHom (Circle.exp t) • u, rotHom (Circle.exp t) • v⟫)
      (⟪rotHom (Circle.exp 0) • u, rotHom (Circle.exp 0) • rotGenerator V v⟫ +
        ⟪rotHom (Circle.exp 0) • rotGenerator V u, rotHom (Circle.exp 0) • v⟫) 0 :=
    HasDerivAt.inner ℝ (hasDerivAt_rotExp_smul V u 0) (hasDerivAt_rotExp_smul V v 0)
  have hd2 : HasDerivAt (fun _ : ℝ ↦ ⟪u, v⟫) 0 0 := hasDerivAt_const 0 _
  rw [hconst] at hd1
  have hsum0 := hd1.unique hd2
  simp only [Circle.exp_zero, map_one, one_smul] at hsum0
  linarith

/-- `(rotGenerator V) ^ 2` is symmetric with respect to the real inner product. -/
theorem isSymmetric_rotGenerator_sq (horth : ∀ (g : O2) (w : V), ‖g • w‖ = ‖w‖) :
    (rotGenerator V ^ 2).IsSymmetric := by
  intro u v
  change ⟪(rotGenerator V) ((rotGenerator V) u), v⟫ =
    ⟪u, (rotGenerator V) ((rotGenerator V) v)⟫
  rw [rotGenerator_skew V horth (rotGenerator V u) v,
    rotGenerator_skew V horth u (rotGenerator V v), neg_neg]

/-- `kappa` anticommutes with `rotGenerator V`: $\kappa (A v) = -A(\kappa v)$. -/
theorem kappa_smul_rotGenerator (v : V) :
    kappa • rotGenerator V v = -rotGenerator V (kappa • v) := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ kappaCLM V (rotHom (Circle.exp s) • v))
      (kappaCLM V (rotHom (Circle.exp 0) • rotGenerator V v)) 0 :=
    (kappaCLM V).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_rotExp_smul V v 0)
  have hfun : (fun s : ℝ ↦ kappaCLM V (rotHom (Circle.exp s) • v)) =
      fun s : ℝ ↦ rotHom (Circle.exp (-s)) • (kappa • v) := by
    ext s
    rw [kappaCLM_apply, ← mul_smul, ← mul_smul, kappa_mul_rot, Circle.exp_neg]
  have hd2 : HasDerivAt (fun s : ℝ ↦ rotHom (Circle.exp (-s)) • (kappa • v))
      (-(rotHom (Circle.exp (-0)) • rotGenerator V (kappa • v))) 0 := by
    have hcomp := (hasDerivAt_rotExp_smul V (kappa • v) (-0)).scomp 0 (hasDerivAt_id (0 : ℝ)).neg
    rw [neg_one_smul] at hcomp
    exact hcomp
  rw [← hfun] at hd2
  have heq := hd1.unique hd2
  simpa using heq

/-- A vector `v : V` is fixed by `SO2` iff `rotGenerator V v = 0`. -/
theorem mem_fixedSubmodule_SO2_iff_rotGenerator_eq_zero (v : V) :
    v ∈ Dynamics.fixedSubmodule ℝ SO2 V ↔ rotGenerator V v = 0 := by
  rw [Dynamics.mem_fixedSubmodule_iff]
  constructor
  · intro hv
    have hconst : (fun s : ℝ ↦ rotHom (Circle.exp s) • v) = fun _ ↦ v := by
      ext s
      exact hv (rotHom (Circle.exp s)) (rotHom_mem_SO2 _)
    have hd1 : HasDerivAt (fun s : ℝ ↦ rotHom (Circle.exp s) • v)
        (rotHom (Circle.exp 0) • rotGenerator V v) 0 := hasDerivAt_rotExp_smul V v 0
    have hd2 : HasDerivAt (fun _ : ℝ ↦ v) 0 0 := hasDerivAt_const 0 v
    rw [hconst] at hd1
    have heq := hd1.unique hd2
    simpa using heq
  · intro hA g hg
    obtain ⟨z, rfl⟩ := exists_rotHom_eq_of_mem_SO2 hg
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have hdiff : Differentiable ℝ (fun s : ℝ ↦ rotHom (Circle.exp s) • v) :=
      fun s ↦ (hasDerivAt_rotExp_smul V v s).differentiableAt
    have hderiv0 : ∀ s : ℝ, deriv (fun u : ℝ ↦ rotHom (Circle.exp u) • v) s = 0 := fun s ↦ by
      rw [(hasDerivAt_rotExp_smul V v s).deriv, hA, smul_zero]
    have hconst := is_const_of_deriv_eq_zero hdiff hderiv0 t 0
    simpa using hconst

/-- Any continuous linear map `T : V →L[ℝ] V` commuting with the `O2`-action commutes with
`rotGenerator V`. -/
theorem continuousLinearMap_comm_rotGenerator {T : V →L[ℝ] V}
    (hT : MulAction.IsEquivariant O2 T) (v : V) :
    T (rotGenerator V v) = rotGenerator V (T v) := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ T (rotHom (Circle.exp s) • v))
      (T (rotHom (Circle.exp 0) • rotGenerator V v)) 0 :=
    T.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_rotExp_smul V v 0)
  have hfun : (fun s : ℝ ↦ T (rotHom (Circle.exp s) • v)) =
      fun s : ℝ ↦ rotHom (Circle.exp s) • T v := by
    ext s
    exact hT (rotHom (Circle.exp s)) v
  have hd2 : HasDerivAt (fun s : ℝ ↦ rotHom (Circle.exp s) • T v)
      (rotHom (Circle.exp 0) • rotGenerator V (T v)) 0 :=
    hasDerivAt_rotExp_smul V (T v) 0
  rw [← hfun] at hd2
  have heq := hd1.unique hd2
  simpa using heq

end RotGenerator

end Papers.arxiv_2510_10901

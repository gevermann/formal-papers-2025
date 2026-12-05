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

public import Papers.arxiv_2510_10901.BurnsideRingO2
public import PaperLib.Dynamics.FixedPoints.EquivariantDegree
public import Mathlib.RepresentationTheory.Basic

/-!
# Irreducible Representations of O(2) and Basic Degrees in A(O(2))

This module formalizes Section 2.3 (`main.tex:71-125`):
- The trivial $O(2)$-representation $\mathcal{V}_0 \simeq \mathbb{R}$ and the $m$-folded
  $O(2)$-representations $\mathcal{V}_m \simeq \mathbb{C}$ ($m \in \mathbb{N}_+$), with
  orthogonality, irreducibility over $\mathbb{R}$, and fixed-point subspace dimensions
  $\dim_{\mathbb{R}} \mathcal{V}_k^H$;
- The basic degrees $\deg_{\mathcal{V}_0} = (O(2))$ and $\deg_{\mathcal{V}_m} = (O(2)) - (D_m)$,
  their uniqueness from the recurrence formula (`eq:RF-1`), and their pairwise product;
- Proposition `prop:key-coeff`: the exact closed-form coefficient $\mathrm{coeff}^{D_{s_0}}$
  of any finite product $\prod_{j=1}^N \deg_{\mathcal{V}_{s_j}}$.
-/

@[expose] public section

namespace Papers.arxiv_2510_10901

open Complex Metric Real

/-! ### Irreducible real $O(2)$-representations $\mathcal{V}_0$ and $\mathcal{V}_m$ -/

/-- The trivial real $O(2)$-representation $\mathcal{V}_0 \simeq \mathbb{R}$. -/
noncomputable def trivialRepO2 : Representation ℝ O2 ℝ :=
  Representation.trivial ℝ O2 ℝ

/-- Action formula for the $m$-folded $O(2)$-representation on $\mathbb{C}$. -/
noncomputable def foldedActionO2 (m : ℕ+) (g : O2) (v : ℂ) : ℂ := by
  classical
  exact if hg : g ∈ SO2 then
    (((circleContinuousMulEquivSO2.symm ⟨g, hg⟩ : Circle) ^ (m : ℕ) : Circle) : ℂ) * v
  else
    have hgk : g * kappa ∈ SO2 := by
      rw [mem_SO2_iff, Matrix.UnitaryGroup.mul_val, Matrix.det_mul,
        det_eq_neg_one_of_notMem_SO2 hg, kappa_det]
      norm_num
    (((circleContinuousMulEquivSO2.symm ⟨g * kappa, hgk⟩ : Circle) ^ (m : ℕ) : Circle) : ℂ) *
      starRingEnd ℂ v

theorem foldedActionO2_rotHom (m : ℕ+) (z : Circle) (v : ℂ) :
    foldedActionO2 m (rotHom z) v = ((z ^ (m : ℕ) : Circle) : ℂ) * v := by
  classical
  have hmem : rotHom z ∈ SO2 := rotHom_mem_SO2 z
  have heq : (⟨rotHom z, hmem⟩ : SO2) = circleContinuousMulEquivSO2 z := rfl
  simp only [foldedActionO2, hmem, ↓reduceDIte, heq, ContinuousMulEquiv.symm_apply_apply]

theorem foldedActionO2_rotHom_mul_kappa (m : ℕ+) (z : Circle) (v : ℂ) :
    foldedActionO2 m (rotHom z * kappa) v =
      ((z ^ (m : ℕ) : Circle) : ℂ) * starRingEnd ℂ v := by
  classical
  have hnmem : rotHom z * kappa ∉ SO2 := by
    intro h
    have hk : (rotHom z)⁻¹ * (rotHom z * kappa) ∈ SO2 :=
      SO2.mul_mem (SO2.inv_mem (rotHom_mem_SO2 z)) h
    simp only [inv_mul_cancel_left] at hk
    exact kappa_notMem_SO2 hk
  have heq : (⟨(rotHom z * kappa) * kappa, by
      rw [mem_SO2_iff, Matrix.UnitaryGroup.mul_val, Matrix.det_mul,
        det_eq_neg_one_of_notMem_SO2 hnmem, kappa_det]
      norm_num⟩ : SO2) = circleContinuousMulEquivSO2 z := by
    apply Subtype.ext
    simp [mul_assoc]
  simp only [foldedActionO2, hnmem, ↓reduceDIte, heq, ContinuousMulEquiv.symm_apply_apply]

private lemma isOpen_SO2 : IsOpen (SO2 : Set O2) := by
  have hdet : Continuous fun g : O2 ↦ (g : Matrix (Fin 2) (Fin 2) ℝ).det :=
    (Continuous.matrix_det continuous_id).comp continuous_subtype_val
  have hcompl : (SO2 : Set O2)ᶜ =
      (fun g : O2 ↦ (g : Matrix (Fin 2) (Fin 2) ℝ).det) ⁻¹' {-1} := by
    ext g
    simp only [Set.mem_compl_iff, SetLike.mem_coe, mem_SO2_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨det_eq_neg_one_of_notMem_SO2, fun h h1 ↦ by linarith⟩
  rw [← compl_compl (SO2 : Set O2), isOpen_compl_iff, hcompl]
  exact isClosed_singleton.preimage hdet

private lemma continuous_foldedActionO2_prod (m : ℕ+) :
    Continuous (fun p : O2 × ℂ ↦ foldedActionO2 m p.1 p.2) := by
  let c : O2 → ℂ := fun g ↦
    (((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℝ) : ℂ) +
      (((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℝ) : ℂ) * Complex.I
  have hmat : Continuous fun g : O2 ↦ (g : Matrix (Fin 2) (Fin 2) ℝ) := continuous_subtype_val
  have hc : Continuous c :=
    (Complex.continuous_ofReal.comp (Continuous.matrix_elem hmat 0 0)).add
      ((Complex.continuous_ofReal.comp (Continuous.matrix_elem hmat 1 0)).mul continuous_const)
  have hf1 : Continuous fun p : O2 × ℂ ↦ c p.1 ^ (m : ℕ) * p.2 :=
    ((hc.comp continuous_fst).pow (m : ℕ)).mul continuous_snd
  have hf2 : Continuous fun p : O2 × ℂ ↦ c (p.1 * kappa) ^ (m : ℕ) * starRingEnd ℂ p.2 :=
    ((hc.comp (continuous_fst.mul continuous_const)).pow (m : ℕ)).mul
      (Complex.continuous_conj.comp continuous_snd)
  have hU1 : ContinuousOn (fun p : O2 × ℂ ↦ foldedActionO2 m p.1 p.2)
      ((SO2 : Set O2) ×ˢ Set.univ) := by
    refine hf1.continuousOn.congr fun p hp ↦ ?_
    have hg : p.1 ∈ SO2 := hp.1
    simp only [foldedActionO2, hg, ↓reduceDIte, Circle.coe_pow]
    rfl
  have hU2 : ContinuousOn (fun p : O2 × ℂ ↦ foldedActionO2 m p.1 p.2)
      ((SO2 : Set O2)ᶜ ×ˢ Set.univ) := by
    refine hf2.continuousOn.congr fun p hp ↦ ?_
    have hg : p.1 ∉ SO2 := hp.1
    simp only [foldedActionO2, hg, ↓reduceDIte, Circle.coe_pow]
    rfl
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  by_cases hp : p.1 ∈ SO2
  · exact hU1.continuousAt ((isOpen_SO2.prod isOpen_univ).mem_nhds ⟨hp, Set.mem_univ _⟩)
  · exact hU2.continuousAt
      ((isClosed_SO2.isOpen_compl.prod isOpen_univ).mem_nhds ⟨hp, Set.mem_univ _⟩)

/-- Continuity in $g \in O(2)$ of the $m$-folded action $g \mapsto \mathrm{foldedActionO2}\,m\,g\,v$
for every fixed vector $v \in \mathbb{C}$. -/
theorem continuous_foldedActionO2 (m : ℕ+) (v : ℂ) :
    Continuous (fun g : O2 ↦ foldedActionO2 m g v) :=
  (continuous_foldedActionO2_prod m).comp (continuous_id.prodMk continuous_const)

private lemma starRingEnd_circle_coe (z : Circle) :
    starRingEnd ℂ (z : ℂ) = ((z⁻¹ : Circle) : ℂ) := by
  apply Complex.ext <;> simp

/-- The $m$-folded irreducible real $O(2)$-representation $\mathcal{V}_m \simeq \mathbb{C}$
($m \in \mathbb{N}_+$) with $e^{i\theta} v := e^{i m \theta} v$ and $\kappa v := \overline{v}$
(`main.tex:72-76`). -/
noncomputable def foldedRepO2 (m : ℕ+) : Representation ℝ O2 ℂ where
  toFun g :=
    { toFun := foldedActionO2 m g
      map_add' := fun u v ↦ by
        rcases o2_eq_rotHom_or_rotHom_mul_kappa g with ⟨z, rfl⟩ | ⟨z, rfl⟩
        · simp only [foldedActionO2_rotHom, mul_add]
        · simp only [foldedActionO2_rotHom_mul_kappa, map_add, mul_add]
      map_smul' := fun r v ↦ by
        rcases o2_eq_rotHom_or_rotHom_mul_kappa g with ⟨z, rfl⟩ | ⟨z, rfl⟩
        · simp only [foldedActionO2_rotHom, Complex.real_smul, RingHom.id_apply]
          ring
        · simp only [foldedActionO2_rotHom_mul_kappa, Complex.real_smul, map_mul,
            Complex.conj_ofReal, RingHom.id_apply]
          ring }
  map_one' := by
    ext v
    have h1 : (1 : O2) = rotHom 1 := (map_one rotHom).symm
    change foldedActionO2 m 1 v = v
    rw [h1, foldedActionO2_rotHom]
    simp
  map_mul' g h := by
    ext v
    change foldedActionO2 m (g * h) v = foldedActionO2 m g (foldedActionO2 m h v)
    rcases o2_eq_rotHom_or_rotHom_mul_kappa g with ⟨z, rfl⟩ | ⟨z, rfl⟩ <;>
      rcases o2_eq_rotHom_or_rotHom_mul_kappa h with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [← map_mul, foldedActionO2_rotHom, foldedActionO2_rotHom, foldedActionO2_rotHom,
        mul_pow, Circle.coe_mul]
      ring
    · rw [← mul_assoc, ← map_mul, foldedActionO2_rotHom_mul_kappa, foldedActionO2_rotHom,
        foldedActionO2_rotHom_mul_kappa, mul_pow, Circle.coe_mul]
      ring
    · have hgh : rotHom z * kappa * rotHom w = rotHom (z * w⁻¹) * kappa := by
        calc
          rotHom z * kappa * rotHom w = rotHom z * (kappa * rotHom w) := mul_assoc _ _ _
          _ = rotHom z * (rotHom w⁻¹ * kappa) := by rw [kappa_mul_rot]
          _ = (rotHom z * rotHom w⁻¹) * kappa := (mul_assoc _ _ _).symm
          _ = rotHom (z * w⁻¹) * kappa := by rw [map_mul]
      rw [hgh, foldedActionO2_rotHom_mul_kappa, foldedActionO2_rotHom,
        foldedActionO2_rotHom_mul_kappa, map_mul, starRingEnd_circle_coe, ← inv_pow,
        mul_pow, Circle.coe_mul]
      ring
    · have hgh : rotHom z * kappa * (rotHom w * kappa) = rotHom (z * w⁻¹) := by
        calc
          rotHom z * kappa * (rotHom w * kappa)
              = rotHom z * (kappa * rotHom w * kappa) := by group
          _ = rotHom z * rotHom w⁻¹ := by rw [kappa_mul_rot_mul_kappa]
          _ = rotHom (z * w⁻¹) := (map_mul rotHom z w⁻¹).symm
      rw [hgh, foldedActionO2_rotHom, foldedActionO2_rotHom_mul_kappa,
        foldedActionO2_rotHom_mul_kappa, map_mul, starRingEnd_circle_coe, ← inv_pow,
        starRingEnd_self_apply, mul_pow, Circle.coe_mul]
      ring

/-- Action of a rotation `rotHom z` in `foldedRepO2 m`. -/
@[simp]
theorem foldedRepO2_rotHom (m : ℕ+) (z : Circle) (v : ℂ) :
    foldedRepO2 m (rotHom z) v = ((z ^ (m : ℕ) : Circle) : ℂ) * v :=
  foldedActionO2_rotHom m z v

/-- Action of an exponential rotation `rotHom (Circle.exp θ)` in `foldedRepO2 m`. -/
theorem foldedRepO2_rotHom_exp (m : ℕ+) (θ : ℝ) (v : ℂ) :
    foldedRepO2 m (rotHom (Circle.exp θ)) v = Complex.exp (↑(m : ℕ) * θ * Complex.I) * v := by
  rw [foldedRepO2_rotHom, ← Circle.exp_natCast_mul, Circle.coe_exp]
  push_cast
  rfl

/-- Action of a reflection `rotHom z * kappa` in `foldedRepO2 m`. -/
theorem foldedRepO2_rotHom_mul_kappa (m : ℕ+) (z : Circle) (v : ℂ) :
    foldedRepO2 m (rotHom z * kappa) v = ((z ^ (m : ℕ) : Circle) : ℂ) * starRingEnd ℂ v :=
  foldedActionO2_rotHom_mul_kappa m z v

/-- Action of `kappa` in `foldedRepO2 m` is complex conjugation. -/
@[simp]
theorem foldedRepO2_kappa (m : ℕ+) (v : ℂ) :
    foldedRepO2 m kappa v = starRingEnd ℂ v := by
  have hk : kappa = rotHom 1 * kappa := by simp
  rw [hk, foldedRepO2_rotHom_mul_kappa]
  simp

/-- Every `foldedRepO2 m` is an orthogonal $O(2)$-representation (`‖g • v‖ = ‖v‖`). -/
theorem foldedRepO2_orthogonal (m : ℕ+) (g : O2) (v : ℂ) :
    ‖foldedRepO2 m g v‖ = ‖v‖ := by
  rcases o2_eq_rotHom_or_rotHom_mul_kappa g with ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> simp

/-- Every $m$-folded $O(2)$-representation $\mathcal{V}_m$ ($m \ge 1$) is irreducible over
$\mathbb{R}$: its only $O(2)$-invariant $\mathbb{R}$-subspaces are `⊥` and `⊤`. -/
theorem foldedRepO2_irreducible (m : ℕ+) (W : Submodule ℝ ℂ)
    (hinv : ∀ g : O2, ∀ v ∈ W, foldedRepO2 m g v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W).mp hbot
    have hv_conj : starRingEnd ℂ v ∈ W := by
      simpa using hinv kappa v hvW
    have hre_mem : (2 * v.re) • (1 : ℂ) ∈ W := by
      have hsum : v + starRingEnd ℂ v ∈ W := W.add_mem hvW hv_conj
      have heq : v + starRingEnd ℂ v = (2 * v.re) • (1 : ℂ) := by
        apply Complex.ext <;> simp [two_mul]
      rwa [heq] at hsum
    have him_mem : (2 * v.im) • Complex.I ∈ W := by
      have hdiff : v - starRingEnd ℂ v ∈ W := W.sub_mem hvW hv_conj
      have heq : v - starRingEnd ℂ v = (2 * v.im) • Complex.I := by
        apply Complex.ext <;> simp [two_mul]
      rwa [heq] at hdiff
    let zQuarter : Circle := Circle.exp (π / (2 * (m : ℝ)))
    have hzQuarter_pow : ((zQuarter ^ (m : ℕ) : Circle) : ℂ) = Complex.I := by
      have hm0 : ((m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.ne_zero
      rw [← Circle.exp_natCast_mul]
      have harg : ((m : ℕ) : ℝ) * (π / (2 * (m : ℝ))) = π / 2 := by
        field_simp
      rw [harg]
      apply Complex.ext <;> simp
    have h_one_to_I : (1 : ℂ) ∈ W → Complex.I ∈ W := fun h1 ↦ by
      have hrot := hinv (rotHom zQuarter) (1 : ℂ) h1
      rw [foldedRepO2_rotHom, hzQuarter_pow, mul_one] at hrot
      exact hrot
    have h_I_to_one : Complex.I ∈ W → (1 : ℂ) ∈ W := fun hI ↦ by
      have hrot := hinv (rotHom zQuarter) Complex.I hI
      rw [foldedRepO2_rotHom, hzQuarter_pow, Complex.I_mul_I] at hrot
      simpa using W.neg_mem hrot
    have h1_and_I : (1 : ℂ) ∈ W ∧ Complex.I ∈ W := by
      by_cases hre : v.re = 0
      · have him : v.im ≠ 0 := fun him ↦ hv0 (Complex.ext hre him)
        have hI : Complex.I ∈ W := by
          have hsc := W.smul_mem (2 * v.im)⁻¹ him_mem
          rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero him), one_smul] at hsc
          exact hsc
        exact ⟨h_I_to_one hI, hI⟩
      · have h1 : (1 : ℂ) ∈ W := by
          have hsc := W.smul_mem (2 * v.re)⁻¹ hre_mem
          rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hre), one_smul] at hsc
          exact hsc
        exact ⟨h1, h_one_to_I h1⟩
    rw [eq_top_iff]
    intro c _
    have hdecomp : c = c.re • (1 : ℂ) + c.im • Complex.I := by
      apply Complex.ext <;> simp
    rw [hdecomp]
    exact W.add_mem (W.smul_mem c.re h1_and_I.1) (W.smul_mem c.im h1_and_I.2)

/-! ### Fixed-point subspace dimensions $\dim_{\mathbb{R}} \mathcal{V}_k^H$ -/

/-- Carrier of the trivial real $O(2)$-representation $\mathcal{V}_0 \simeq \mathbb{R}$ equipped
with the trivial `DistribMulAction O2` (`g • v = v`), `SMulCommClass O2 ℝ`, and continuity
instances for `Dynamics.fixedSubmodule`. -/
def TrivialRepSpace : Type := ℝ

/-- Interpret `v : TrivialRepSpace` as a real number. -/
def TrivialRepSpace.toReal (v : TrivialRepSpace) : ℝ := v

/-- View a real number `r : ℝ` as an element of `TrivialRepSpace`. -/
def TrivialRepSpace.ofReal (r : ℝ) : TrivialRepSpace := r

noncomputable instance : NormedAddCommGroup TrivialRepSpace :=
  inferInstanceAs (NormedAddCommGroup ℝ)

noncomputable instance : NormedSpace ℝ TrivialRepSpace :=
  inferInstanceAs (NormedSpace ℝ ℝ)

noncomputable instance : InnerProductSpace ℝ TrivialRepSpace :=
  inferInstanceAs (InnerProductSpace ℝ ℝ)

instance : FiniteDimensional ℝ TrivialRepSpace :=
  inferInstanceAs (FiniteDimensional ℝ ℝ)

instance : DistribMulAction O2 TrivialRepSpace where
  smul _ v := v
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

instance : SMulCommClass O2 ℝ TrivialRepSpace where
  smul_comm _ _ _ := rfl

instance : ContinuousConstSMul O2 TrivialRepSpace where
  continuous_const_smul _ := continuous_id

instance : ContinuousSMul O2 TrivialRepSpace where
  continuous_smul := continuous_snd

/-- Fixed-point subspace of `TrivialRepSpace` under any subgroup `H ≤ O2` has
$\mathbb{R}$-dimension `1`. -/
@[simp]
theorem finrank_fixedSubmodule_trivialRepSpace (H : Subgroup O2) :
    Module.finrank ℝ (Dynamics.fixedSubmodule ℝ H TrivialRepSpace) = 1 := by
  have htop : Dynamics.fixedSubmodule ℝ H TrivialRepSpace = ⊤ := by
    rw [eq_top_iff]
    intro v _ g _
    rfl
  rw [htop, finrank_top]
  exact Module.finrank_self ℝ

/-- Carrier of the $m$-folded representation $\mathcal{V}_m \simeq \mathbb{C}$ equipped with
its `DistribMulAction O2` and `SMulCommClass O2 ℝ` instances for `Dynamics.fixedSubmodule`. -/
def FoldedRepSpace (_m : ℕ+) : Type := ℂ

/-- Interpret `v : FoldedRepSpace m` as a complex number. -/
def FoldedRepSpace.toComplex {m : ℕ+} (v : FoldedRepSpace m) : ℂ := v

/-- View a complex number `z : ℂ` as an element of `FoldedRepSpace m`. -/
def FoldedRepSpace.ofComplex {m : ℕ+} (z : ℂ) : FoldedRepSpace m := z

noncomputable instance (_m : ℕ+) : NormedAddCommGroup (FoldedRepSpace _m) :=
  inferInstanceAs (NormedAddCommGroup ℂ)

noncomputable instance (_m : ℕ+) : NormedSpace ℝ (FoldedRepSpace _m) :=
  inferInstanceAs (NormedSpace ℝ ℂ)

noncomputable instance (_m : ℕ+) : InnerProductSpace ℝ (FoldedRepSpace _m) :=
  inferInstanceAs (InnerProductSpace ℝ ℂ)

instance (_m : ℕ+) : FiniteDimensional ℝ (FoldedRepSpace _m) :=
  inferInstanceAs (FiniteDimensional ℝ ℂ)

noncomputable instance (m : ℕ+) : DistribMulAction O2 (FoldedRepSpace m) where
  smul g v := FoldedRepSpace.ofComplex (foldedRepO2 m g v.toComplex)
  one_smul v := by
    change FoldedRepSpace.ofComplex (foldedRepO2 m 1 v.toComplex) = v
    rw [map_one]; rfl
  mul_smul g h v := by
    change FoldedRepSpace.ofComplex (foldedRepO2 m (g * h) v.toComplex) =
      FoldedRepSpace.ofComplex (foldedRepO2 m g (foldedRepO2 m h v.toComplex))
    rw [map_mul]; rfl
  smul_zero g := by
    change FoldedRepSpace.ofComplex (foldedRepO2 m g 0) = 0; rw [map_zero]; rfl
  smul_add g u v := by
    change FoldedRepSpace.ofComplex (foldedRepO2 m g (u.toComplex + v.toComplex)) =
      FoldedRepSpace.ofComplex (foldedRepO2 m g u.toComplex) +
        FoldedRepSpace.ofComplex (foldedRepO2 m g v.toComplex)
    rw [map_add]; rfl

instance (m : ℕ+) : SMulCommClass O2 ℝ (FoldedRepSpace m) where
  smul_comm g r v := by
    change FoldedRepSpace.ofComplex (foldedRepO2 m g (r • v.toComplex)) =
      r • FoldedRepSpace.ofComplex (foldedRepO2 m g v.toComplex)
    rw [map_smul]; rfl

instance (m : ℕ+) : ContinuousConstSMul O2 (FoldedRepSpace m) where
  continuous_const_smul _ :=
    (continuous_foldedActionO2_prod m).comp (continuous_const.prodMk continuous_id)

instance (m : ℕ+) : ContinuousSMul O2 (FoldedRepSpace m) where
  continuous_smul := continuous_foldedActionO2_prod m

private lemma foldedRepSpace_smul_toComplex {m : ℕ+} (g : O2) (v : FoldedRepSpace m) :
    (g • v).toComplex = foldedRepO2 m g v.toComplex := rfl

private lemma foldedRepSpace_ext {m : ℕ+} {u v : FoldedRepSpace m}
    (h : u.toComplex = v.toComplex) : u = v := h

@[simp] private lemma foldedRepSpace_toComplex_zero {m : ℕ+} :
    (0 : FoldedRepSpace m).toComplex = 0 := rfl

@[simp] private lemma foldedRepSpace_toComplex_ofComplex {m : ℕ+} (z : ℂ) :
    (FoldedRepSpace.ofComplex (m := m) z).toComplex = z := rfl

@[simp] private lemma foldedRepSpace_toComplex_smul {m : ℕ+} (r : ℝ) (v : FoldedRepSpace m) :
    (r • v).toComplex = r • v.toComplex := rfl

/-- The $O(2)$-action on `FoldedRepSpace m` preserves the canonical real inner product. -/
theorem inner_foldedRepO2_smul (m : ℕ+) (g : O2) (u v : FoldedRepSpace m) :
    @inner ℝ (FoldedRepSpace m) _ (g • u) (g • v) = @inner ℝ (FoldedRepSpace m) _ u v := by
  have hnorm (w : FoldedRepSpace m) : ‖g • w‖ = ‖w‖ :=
    foldedRepO2_orthogonal m g w.toComplex
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← smul_add, hnorm (u + v), hnorm u, hnorm v]

private lemma foldedRepO2_half_rot_fixed_eq_zero {m : ℕ+} {z : ℂ}
    (hrot : foldedRepO2 m (rotHom (Circle.exp (π / (m : ℝ)))) z = z) : z = 0 := by
  have hzHalf : (((Circle.exp (π / (m : ℝ)) : Circle) ^ (m : ℕ) : Circle) : ℂ) = -1 := by
    have hm0 : ((m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.ne_zero
    rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ hm0]
    apply Complex.ext <;> simp
  rw [foldedRepO2_rotHom, hzHalf, neg_one_mul] at hrot
  apply Complex.ext
  · have := congrArg Complex.re hrot; simp at this; simp; linarith
  · have := congrArg Complex.im hrot; simp at this; simp; linarith

private lemma foldedRepO2_circleGen_fixed_eq_zero {m k : ℕ+} (hdvd : ¬ (k : ℕ) ∣ (m : ℕ))
    {z : ℂ} (hrot : foldedRepO2 m (rotHom (circleGen k)) z = z) : z = 0 := by
  rw [foldedRepO2_rotHom] at hrot
  have hne1 : ((circleGen k ^ (m : ℕ) : Circle) : ℂ) ≠ 1 := fun heq ↦ hdvd <| by
    have hc : circleGen k ^ (m : ℕ) = 1 := Circle.ext heq
    rwa [← orderOf_dvd_iff_pow_eq_one, orderOf_circleGen] at hc
  have hmul : (((circleGen k ^ (m : ℕ) : Circle) : ℂ) - 1) * z = 0 := by linear_combination hrot
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne1)

/-- Fixed-point subspace of `FoldedRepSpace m` under all of `O2` has $\mathbb{R}$-dimension `0`. -/
@[simp]
theorem finrank_fixedSubmodule_foldedRepSpace_top (m : ℕ+) :
    Module.finrank ℝ (Dynamics.fixedSubmodule ℝ (⊤ : Subgroup O2) (FoldedRepSpace m)) = 0 := by
  have hbot : Dynamics.fixedSubmodule ℝ (⊤ : Subgroup O2) (FoldedRepSpace m) =
      (⊥ : Submodule ℝ (FoldedRepSpace m)) := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    exact foldedRepSpace_ext (foldedRepO2_half_rot_fixed_eq_zero
      (congrArg FoldedRepSpace.toComplex (hv _ (Subgroup.mem_top _))))
  rw [hbot, finrank_bot]

/-- Fixed-point subspace of `FoldedRepSpace m` under `SO2` has $\mathbb{R}$-dimension `0`. -/
@[simp]
theorem finrank_fixedSubmodule_foldedRepSpace_SO2 (m : ℕ+) :
    Module.finrank ℝ (Dynamics.fixedSubmodule ℝ SO2 (FoldedRepSpace m)) = 0 := by
  have hbot : Dynamics.fixedSubmodule ℝ SO2 (FoldedRepSpace m) =
      (⊥ : Submodule ℝ (FoldedRepSpace m)) := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    exact foldedRepSpace_ext (foldedRepO2_half_rot_fixed_eq_zero
      (congrArg FoldedRepSpace.toComplex (hv _ (rotHom_mem_SO2 _))))
  rw [hbot, finrank_bot]

/-- Fixed-point subspace of `FoldedRepSpace m` under `dihedralSubgroupO2 k` has
$\mathbb{R}$-dimension `1` if $k \mid m$, and `0` otherwise. -/
@[simp]
theorem finrank_fixedSubmodule_foldedRepSpace_dihedral (m k : ℕ+) :
    Module.finrank ℝ (Dynamics.fixedSubmodule ℝ (dihedralSubgroupO2 k) (FoldedRepSpace m)) =
      if (k : ℕ) ∣ (m : ℕ) then 1 else 0 := by
  split_ifs with hdvd
  · have hline : Dynamics.fixedSubmodule ℝ (dihedralSubgroupO2 k) (FoldedRepSpace m) =
        Submodule.span ℝ {FoldedRepSpace.ofComplex 1} := by
      ext v
      rw [Dynamics.mem_fixedSubmodule_iff, Submodule.mem_span_singleton]
      constructor
      · intro hv
        have hkap := congrArg FoldedRepSpace.toComplex (hv kappa (kappa_mem_dihedralSubgroupO2 k))
        rw [foldedRepSpace_smul_toComplex, foldedRepO2_kappa] at hkap
        have him : v.toComplex.im = 0 := by have := congrArg Complex.im hkap; simp at this; linarith
        refine ⟨v.toComplex.re, foldedRepSpace_ext (Complex.ext (by simp) (by simp [him]))⟩
      · rintro ⟨r, rfl⟩ g hg
        apply foldedRepSpace_ext
        rw [foldedRepSpace_smul_toComplex]
        rcases mem_dihedralSubgroupO2_iff.mp hg with ⟨z, hz, rfl | rfl⟩
        · rcases hdvd with ⟨d, hd⟩
          have hzm : z ^ (m : ℕ) = 1 := by rw [hd, pow_mul, hz, one_pow]
          change foldedRepO2 m (rotHom z) (r • (1 : ℂ)) = r • (1 : ℂ)
          rw [foldedRepO2_rotHom, hzm, Circle.coe_one, one_mul]
        · rcases hdvd with ⟨d, hd⟩
          have hzm : z ^ (m : ℕ) = 1 := by rw [hd, pow_mul, hz, one_pow]
          change foldedRepO2 m (rotHom z * kappa) (r • (1 : ℂ)) = r • (1 : ℂ)
          rw [foldedRepO2_rotHom_mul_kappa, hzm, Circle.coe_one, one_mul, Complex.real_smul,
            map_mul, Complex.conj_ofReal, map_one]
    rw [hline]
    exact finrank_span_singleton
      (fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (congrArg FoldedRepSpace.toComplex h))
  · have hbot : Dynamics.fixedSubmodule ℝ (dihedralSubgroupO2 k) (FoldedRepSpace m) =
        (⊥ : Submodule ℝ (FoldedRepSpace m)) := by
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_bot]
      have hgen : rotHom (circleGen k) ∈ dihedralSubgroupO2 k :=
        rotHom_mem_dihedralSubgroupO2_iff.mpr (by rw [← orderOf_dvd_iff_pow_eq_one,
          orderOf_circleGen])
      exact foldedRepSpace_ext (foldedRepO2_circleGen_fixed_eq_zero hdvd
        (congrArg FoldedRepSpace.toComplex (hv _ hgen)))
    rw [hbot, finrank_bot]

/-- Fixed-point subspace of `FoldedRepSpace m` under `cyclicSubgroupO2 k` has
$\mathbb{R}$-dimension `2` if $k \mid m$, and `0` otherwise. -/
@[simp]
theorem finrank_fixedSubmodule_foldedRepSpace_cyclic (m k : ℕ+) :
    Module.finrank ℝ (Dynamics.fixedSubmodule ℝ (cyclicSubgroupO2 k) (FoldedRepSpace m)) =
      if (k : ℕ) ∣ (m : ℕ) then 2 else 0 := by
  split_ifs with hdvd
  · have htop : Dynamics.fixedSubmodule ℝ (cyclicSubgroupO2 k) (FoldedRepSpace m) =
        (⊤ : Submodule ℝ (FoldedRepSpace m)) := by
      rw [eq_top_iff]
      intro v _ g hg
      apply foldedRepSpace_ext
      rw [foldedRepSpace_smul_toComplex]
      rcases mem_cyclicSubgroupO2_iff.mp hg with ⟨z, hz, rfl⟩
      rcases hdvd with ⟨d, hd⟩
      have hzm : z ^ (m : ℕ) = 1 := by rw [hd, pow_mul, hz, one_pow]
      rw [foldedRepO2_rotHom, hzm, Circle.coe_one, one_mul]
    rw [htop, finrank_top]
    change Module.finrank ℝ ℂ = 2
    rw [Complex.equivRealProdCLM.toLinearEquiv.finrank_eq, Module.finrank_prod,
      Module.finrank_self]
  · have hbot : Dynamics.fixedSubmodule ℝ (cyclicSubgroupO2 k) (FoldedRepSpace m) =
        (⊥ : Submodule ℝ (FoldedRepSpace m)) := by
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_bot]
      have hgen : rotHom (circleGen k) ∈ cyclicSubgroupO2 k :=
        rotHom_mem_cyclicSubgroupO2_iff.mpr (by rw [← orderOf_dvd_iff_pow_eq_one,
          orderOf_circleGen])
      exact foldedRepSpace_ext (foldedRepO2_circleGen_fixed_eq_zero hdvd
        (congrArg FoldedRepSpace.toComplex (hv _ hgen)))
    rw [hbot, finrank_bot]

/-! ### Basic degrees $\deg_{\mathcal{V}_k} \in A(O(2))$ and pairwise products -/

/-- The $k$-th basic degree $\deg_{\mathcal{V}_k} \in A(O(2))$ (`main.tex:78-81`):
$\deg_{\mathcal{V}_0} = (O(2))$ and $\deg_{\mathcal{V}_m} = (O(2)) - (D_m)$ for $m \ge 1$. -/
noncomputable def basicDegreeO2 : ℕ → BurnsideRingO2
  | 0 => basisO2
  | m + 1 => basisO2 - basisDihedral ⟨m + 1, Nat.succ_pos m⟩

@[simp]
theorem basicDegreeO2_zero : basicDegreeO2 0 = basisO2 := rfl

@[simp]
theorem basicDegreeO2_pnat (m : ℕ+) :
    basicDegreeO2 (m : ℕ) = basisO2 - basisDihedral m := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero m.ne_zero
  have hm : (⟨n + 1, Nat.succ_pos n⟩ : ℕ+) = m := PNat.coe_injective hn.symm
  rw [hn, basicDegreeO2, hm]

/-- Closed mark of `basicDegreeO2 (m : ℕ)` at `(O(2))` for $m \in \mathbb{N}_+$:
$\Phi_{O(2)}(\deg_{\mathcal{V}_m}) = (-1)^{\dim_{\mathbb{R}} \mathcal{V}_m^{O(2)}} = 1$. -/
theorem markO2_basicDegreeO2_top (m : ℕ+) :
    markO2 (OrbitType.mk ⊤) (basicDegreeO2 (m : ℕ)) =
      (-1 : ℤ) ^
        Module.finrank ℝ
          (Dynamics.fixedSubmodule ℝ (⊤ : Subgroup O2) (FoldedRepSpace m)) := by
  rw [basicDegreeO2_pnat, map_sub, markO2_basisO2, markO2_top_basisDihedral, sub_zero,
    finrank_fixedSubmodule_foldedRepSpace_top, pow_zero]

/-- Closed mark of `basicDegreeO2 (m : ℕ)` at `(SO(2))` for $m \in \mathbb{N}_+$:
$\Phi_{SO(2)}(\deg_{\mathcal{V}_m}) = (-1)^{\dim_{\mathbb{R}} \mathcal{V}_m^{SO(2)}} = 1$. -/
theorem markO2_basicDegreeO2_SO2 (m : ℕ+) :
    markO2 (OrbitType.mk SO2) (basicDegreeO2 (m : ℕ)) =
      (-1 : ℤ) ^
        Module.finrank ℝ
          (Dynamics.fixedSubmodule ℝ SO2 (FoldedRepSpace m)) := by
  rw [basicDegreeO2_pnat, map_sub, markO2_basisO2, markO2_SO2_basisDihedral, sub_zero,
    finrank_fixedSubmodule_foldedRepSpace_SO2, pow_zero]

/-- Closed marks of `basicDegreeO2 (m : ℕ)` for $m \in \mathbb{N}_+$:
$\Phi_{D_k}(\deg_{\mathcal{V}_m}) = (-1)^{\dim_{\mathbb{R}} \mathcal{V}_m^{D_k}}$. -/
theorem markO2_basicDegreeO2_dihedral (m k : ℕ+) :
    markO2 (OrbitType.mk (dihedralSubgroupO2 k)) (basicDegreeO2 (m : ℕ)) =
      (-1 : ℤ) ^
        Module.finrank ℝ
          (Dynamics.fixedSubmodule ℝ (dihedralSubgroupO2 k) (FoldedRepSpace m)) := by
  rw [basicDegreeO2_pnat, map_sub, markO2_basisO2, markO2_dihedral_basisDihedral]
  simp only [finrank_fixedSubmodule_foldedRepSpace_dihedral]
  split_ifs <;> norm_num

/-- Product of two non-trivial basic degrees (`main.tex:82-87`, with the corrected $+2(D_l)$ sign):
$\deg_{\mathcal{V}_m} \cdot \deg_{\mathcal{V}_k} = (O(2)) - (D_m) - (D_k) + 2(D_{\gcd(m,k)})$. -/
theorem basicDegreeO2_pnat_mul (m k : ℕ+) :
    basicDegreeO2 (m : ℕ) * basicDegreeO2 (k : ℕ) =
      basisO2 - basisDihedral m - basisDihedral k + (2 : ℤ) • basisDihedral (pnatGcd m k) := by
  rw [basicDegreeO2_pnat, basicDegreeO2_pnat, sub_mul, mul_sub, mul_sub, basisO2_mul_basisO2,
    basisO2_mul_basisDihedral, basisDihedral_mul_basisO2, basisDihedral_mul_basisDihedral]
  abel

/-- Every basic degree is an involution in $A(O(2))$: $\deg_{\mathcal{V}_m}^2 = (O(2))$
(`main.tex:88`). -/
@[simp]
theorem basicDegreeO2_mul_self (k : ℕ) :
    basicDegreeO2 k * basicDegreeO2 k = basisO2 := by
  cases k with
  | zero => simp
  | succ n =>
    let m : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
    have hm : (m : ℕ) = n + 1 := rfl
    have hgcd : pnatGcd m m = m := PNat.coe_injective (Nat.gcd_self (m : ℕ))
    rw [← hm, basicDegreeO2_pnat_mul, hgcd]
    module

/-! ### Proposition `prop:key-coeff`: Coefficients of products of basic degrees -/

/-- Greatest common divisor of a finite set of positive integers (`0` on `∅`). -/
def finsetGcd (I : Finset ℕ+) : ℕ := I.gcd (fun s : ℕ+ ↦ (s : ℕ))

@[simp] theorem finsetGcd_empty : finsetGcd ∅ = 0 := Finset.gcd_empty
@[simp] theorem finsetGcd_singleton (s : ℕ+) : finsetGcd {s} = (s : ℕ) := by simp [finsetGcd]

theorem finsetGcd_insert (a : ℕ+) (I : Finset ℕ+) :
    finsetGcd (insert a I) = Nat.gcd (a : ℕ) (finsetGcd I) := Finset.gcd_insert

theorem finsetGcd_pos_of_nonempty {I : Finset ℕ+} (hI : I.Nonempty) : 0 < finsetGcd I := by
  rcases hI with ⟨s, hs⟩
  exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd hs) s.pos

/-- Totalized positive greatest common divisor `max 1 (finsetGcd I) : ℕ+`, agreeing with
`finsetGcd I` on every nonempty `I : Finset ℕ+`. -/
def pnatFinsetGcd (I : Finset ℕ+) : ℕ+ :=
  ⟨max 1 (finsetGcd I), Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)⟩

@[simp]
theorem pnatFinsetGcd_coe_of_nonempty {I : Finset ℕ+} (hI : I.Nonempty) :
    ((pnatFinsetGcd I : ℕ+) : ℕ) = finsetGcd I := by
  simp [pnatFinsetGcd, Nat.max_eq_right (finsetGcd_pos_of_nonempty hI)]

private lemma pnatFinsetGcd_insert_nonempty (a : ℕ+) {I : Finset ℕ+} (hI : I.Nonempty) :
    pnatFinsetGcd (insert a I) = pnatGcd a (pnatFinsetGcd I) := by
  apply PNat.coe_injective
  rw [pnatFinsetGcd_coe_of_nonempty (Finset.insert_nonempty a I), finsetGcd_insert,
    pnatGcd_coe, pnatFinsetGcd_coe_of_nonempty hI]

private lemma pnatFinsetGcd_singleton (a : ℕ+) : pnatFinsetGcd {a} = a := by
  apply PNat.coe_injective
  rw [pnatFinsetGcd_coe_of_nonempty (Finset.singleton_nonempty a), finsetGcd_singleton]

/-- Expansion of $\prod_{s \in S} \deg_{\mathcal{V}_s}$ over nonempty subsets $I \subseteq S$
(`main.tex:110-112`). -/
theorem prod_basicDegreeO2_eq_sum_powerset (S : Finset ℕ+) :
    (∏ s ∈ S, basicDegreeO2 (s : ℕ)) =
      basisO2 +
        ∑ I ∈ S.powerset.erase ∅,
          ((-1 : ℤ) ^ I.card * (2 : ℤ) ^ (I.card - 1)) •
            basisDihedral (pnatFinsetGcd I) := by
  classical
  let term : Finset ℕ+ → BurnsideRingO2 := fun I ↦
    ((-1 : ℤ) ^ I.card * (2 : ℤ) ^ (I.card - 1)) • basisDihedral (pnatFinsetGcd I)
  induction S using Finset.induction_on with
  | empty => simp [← one_burnsideRingO2_def]
  | @insert a S ha ih =>
    have ih' : (∏ s ∈ S, basicDegreeO2 (s : ℕ)) = basisO2 + ∑ I ∈ S.powerset.erase ∅, term I := ih
    have hsplit : (insert a S).powerset.erase ∅ =
        (S.powerset.erase ∅) ∪ S.powerset.image (insert a) := by
      ext I
      simp only [Finset.mem_erase, ne_eq, Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
      refine ⟨fun ⟨hne, hsub⟩ ↦ ?_, ?_⟩
      · by_cases haI : a ∈ I
        · refine Or.inr ⟨I.erase a, fun x hx ↦ ?_, Finset.insert_erase haI⟩
          exact (Finset.mem_insert.mp (hsub (Finset.mem_of_mem_erase hx))).resolve_left
            (Finset.ne_of_mem_erase hx)
        · exact Or.inl ⟨hne, fun x hx ↦
            (Finset.mem_insert.mp (hsub hx)).resolve_left fun h ↦ haI (h ▸ hx)⟩
      · rintro (⟨hne, hsub⟩ | ⟨J, hJS, rfl⟩)
        · exact ⟨hne, hsub.trans (Finset.subset_insert a S)⟩
        · exact ⟨Finset.insert_ne_empty a J, Finset.insert_subset_insert a hJS⟩
    have hdisj : Disjoint (S.powerset.erase ∅) (S.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      rintro I hI₁ hI₂
      obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hI₂
      exact ha (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hI₁) (Finset.mem_insert_self a J))
    have hinj : Set.InjOn (insert a) (S.powerset : Set (Finset ℕ+)) := fun I₁ hI₁ I₂ hI₂ heq ↦ by
      rw [← Finset.erase_insert (fun h ↦ ha (Finset.mem_powerset.mp hI₁ h)), heq,
        Finset.erase_insert (fun h ↦ ha (Finset.mem_powerset.mp hI₂ h))]
    have himg : ∑ J ∈ S.powerset, term (insert a J) = (-1 : ℤ) • basisDihedral a +
        ∑ J ∈ S.powerset.erase ∅, ((-1 : ℤ) ^ (J.card + 1) * (2 : ℤ) ^ J.card) •
          basisDihedral (pnatGcd a (pnatFinsetGcd J)) := by
      rw [← Finset.add_sum_erase S.powerset _ (Finset.empty_mem_powerset S)]
      congr 1
      · simp [term, pnatFinsetGcd_singleton]
      · refine Finset.sum_congr rfl fun J hJ ↦ ?_
        have hne := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hJ)
        have haJ : a ∉ J := fun h ↦ ha (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hJ) h)
        simp [term, Finset.card_insert_of_notMem haJ, pnatFinsetGcd_insert_nonempty a hne]
    have hmulO2 : ∑ I ∈ S.powerset.erase ∅, basisO2 * term I =
        ∑ I ∈ S.powerset.erase ∅, term I :=
      Finset.sum_congr rfl fun I _ ↦ by dsimp [term]; rw [mul_smul_comm, basisO2_mul_basisDihedral]
    have hmulD : -(∑ I ∈ S.powerset.erase ∅, basisDihedral a * term I) =
        ∑ I ∈ S.powerset.erase ∅, ((-1 : ℤ) ^ (I.card + 1) * (2 : ℤ) ^ I.card) •
          basisDihedral (pnatGcd a (pnatFinsetGcd I)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun I hI ↦ ?_
      have hcard1 : 1 ≤ I.card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hI))
      dsimp [term]
      rw [mul_smul_comm, basisDihedral_mul_basisDihedral, smul_smul, ← neg_smul]
      congr 1
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hcard1, pow_succ']
      ring
    rw [Finset.prod_insert ha, basicDegreeO2_pnat, ih', hsplit, Finset.sum_union hdisj,
      Finset.sum_image hinj, himg, sub_mul, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum,
      basisO2_mul_basisO2, basisDihedral_mul_basisO2, hmulO2, sub_eq_add_neg, neg_add, hmulD,
      neg_one_smul]
    abel

/-- **Proposition `prop:key-coeff`** (`main.tex:95-125`): for any finite set of distinct
positive basic-degree indices $S = \{s_1, \dots, s_N\} \subset \mathbb{N}_+$ and any
$s_0 \in \mathbb{N}_+$,
$$\mathrm{coeff}^{D_{s_0}}\!\left(\prod_{s \in S} \deg_{\mathcal{V}_s}\right) =
  -[s_0 \in S] + 2 \sum_{\substack{I \subseteq S \\ I \neq \emptyset,\, I \neq \{s_0\}}}
  (-2)^{|I|-2} [s_0 = \gcd(I)].$$ -/
theorem coeffO2_prod_basicDegreeO2 (S : Finset ℕ+) (s₀ : ℕ+) :
    coeffO2 (∏ s ∈ S, basicDegreeO2 (s : ℕ)) (OrbitType.mk (dihedralSubgroupO2 s₀)) =
      -(if s₀ ∈ S then (1 : ℤ) else 0) +
        2 * ∑ I ∈ (S.powerset.erase ∅).erase {s₀},
          (-2 : ℤ) ^ (I.card - 2) * (if (s₀ : ℕ) = finsetGcd I then (1 : ℤ) else 0) := by
  classical
  rw [prod_basicDegreeO2_eq_sum_powerset]
  simp only [coeffO2_add, coeffO2_basisO2_dihedral, zero_add, coeffO2_sum, coeffO2_zsmul,
    coeffO2_basisDihedral_dihedral, mul_ite, mul_one, mul_zero]
  have hterm : (∑ I ∈ S.powerset.erase ∅,
      if pnatFinsetGcd I = s₀ then (-1 : ℤ) ^ I.card * (2 : ℤ) ^ (I.card - 1) else 0) =
      ∑ I ∈ S.powerset.erase ∅, ((-1 : ℤ) ^ I.card * (2 : ℤ) ^ (I.card - 1)) *
        (if (s₀ : ℕ) = finsetGcd I then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    have hne := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hI)
    have heq : (pnatFinsetGcd I = s₀) ↔ (s₀ : ℕ) = finsetGcd I := by
      rw [← PNat.coe_inj, pnatFinsetGcd_coe_of_nonempty hne, eq_comm]
    by_cases hgcd : (s₀ : ℕ) = finsetGcd I <;> simp [heq, hgcd]
  have htail : (∑ I ∈ (S.powerset.erase ∅).erase {s₀},
      ((-1 : ℤ) ^ I.card * (2 : ℤ) ^ (I.card - 1)) *
        (if (s₀ : ℕ) = finsetGcd I then (1 : ℤ) else 0)) =
      2 * ∑ I ∈ (S.powerset.erase ∅).erase {s₀},
        (-2 : ℤ) ^ (I.card - 2) * (if (s₀ : ℕ) = finsetGcd I then (1 : ℤ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    by_cases hgcd : (s₀ : ℕ) = finsetGcd I
    · have hcard2 : 2 ≤ I.card := by
        by_contra hlt
        have hpos : 0 < I.card := Finset.card_pos.mpr
          (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp (Finset.mem_erase.mp hI).2).1)
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (by omega : I.card = 1)
        rw [finsetGcd_singleton] at hgcd
        exact (Finset.mem_erase.mp hI).1 (congrArg singleton (PNat.coe_injective hgcd.symm))
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hcard2
      simp only [hgcd, ↓reduceIte, mul_one, hk, show 2 + k - 1 = k + 1 by omega,
        show 2 + k - 2 = k by omega]
      rw [pow_add, pow_succ',
        show (-2 : ℤ) ^ k = (-1 : ℤ) ^ k * (2 : ℤ) ^ k by rw [← mul_pow]; norm_num]
      ring
    · simp [hgcd]
  rw [hterm]
  by_cases hs₀ : s₀ ∈ S
  · have hmem : ({s₀} : Finset ℕ+) ∈ S.powerset.erase ∅ := by simp [hs₀]
    rw [← Finset.add_sum_erase (S.powerset.erase ∅) _ hmem, htail]; simp [hs₀, finsetGcd_singleton]
  · have hnmem : ({s₀} : Finset ℕ+) ∉ S.powerset.erase ∅ := by simp [hs₀]
    rw [← Finset.erase_eq_of_notMem hnmem, htail]; simp [hs₀]

/-- **Proposition `prop:key-coeff`** (`main.tex:95-100`) indexed by an injective tuple
$s : \mathrm{Fin}\,N \to \mathbb{N}_+$: for any $s_0 \in \mathbb{N}_+$,
$$\mathrm{coeff}^{D_{s_0}}\!\left(\prod_{j=1}^N \deg_{\mathcal{V}_{s_j}}\right) =
  -[s_0 \in \{s_1, \dots, s_N\}] +
  2 \sum_{\substack{I \subseteq \{s_1, \dots, s_N\} \\ I \neq \emptyset,\, I \neq \{s_0\}}}
  (-2)^{|I|-2} [s_0 = \gcd(I)].$$ -/
theorem coeffO2_finProd_basicDegreeO2 {N : ℕ} (s : Fin N → ℕ+) (hs : Function.Injective s)
    (s₀ : ℕ+) :
    coeffO2 (∏ j : Fin N, basicDegreeO2 (s j : ℕ)) (OrbitType.mk (dihedralSubgroupO2 s₀)) =
      -(if s₀ ∈ Finset.univ.image s then (1 : ℤ) else 0) +
        2 * ∑ I ∈ ((Finset.univ.image s).powerset.erase ∅).erase {s₀},
          (-2 : ℤ) ^ (I.card - 2) * (if (s₀ : ℕ) = finsetGcd I then (1 : ℤ) else 0) := by
  have hprod := coeffO2_prod_basicDegreeO2 (Finset.univ.image s) s₀
  rwa [Finset.prod_image fun i _ j _ h ↦ hs h] at hprod

end Papers.arxiv_2510_10901

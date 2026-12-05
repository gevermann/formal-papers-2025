/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Colarusso, Sam Evens, "Orbits on a
   product of two flags and a line and the Bruhat order, I", arXiv:2502.10912,
   https://arxiv.org/abs/2502.10912, DOI: https://doi.org/10.1016/j.jpaa.2025.108100. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10912.MonoidBackground
public import Papers.arxiv_2502_10912.Shareshian
public import PaperLib.GroupTheory.Perm.BruhatCover

/-!
# Orbit Decompositions, Monoid Action Formulas, and Borel Specializations

Continuation of Section 5.1 of Colarusso--Evens (`arXiv:2502.10912`),
proving fiber orbit decompositions and open-orbit monoid action formulas, together with the
specializations to $B_n(K)$ and $B^i$ and the Zariski finiteness / local-closedness hypotheses on
$S_i$-orbits.

## Main declarations

* `Papers.arxiv_2502_10912.parabolicSaturation_complexStable`,
  `Papers.arxiv_2502_10912.prop_stableandnc_complexStable`: Proposition `\label{p:stableandnc}`(1)
  (two-orbit decomposition and $m(s_k) * Q = M \cdot (v s_k \cdot \mathcal{E})$).
* `Papers.arxiv_2502_10912.exists_torusNormalized_rep`,
  `Papers.arxiv_2502_10912.parabolicSaturation_noncompactImaginary`,
  `Papers.arxiv_2502_10912.prop_stableandnc_noncompactImaginary`,
  `Papers.arxiv_2502_10912.stabilizer_swapGL_eq_of_torusNormalized`,
  `Papers.arxiv_2502_10912.orbitEquiv_swapGL_of_torusNormalized`,
  `Papers.arxiv_2502_10912.prop_stableandnc_noncompactImaginary_of_hasRootType`:
  Proposition `\label{p:stableandnc}`(2) (three-orbit decomposition, Cayley-element open orbit
  $m(s_k) * Q = M \cdot (v u_k \cdot \mathcal{E})$, and $M$-stabilizer/orbit equality).
* `Papers.arxiv_2502_10912.prop_complexUnstable_rightMonoidOp`,
  `Papers.arxiv_2502_10912.prop_compactImaginary_rightMonoidOp`:
  fixed-orbit formulas $m(s_k)*Q = Q$ for complex unstable and compact imaginary roots.
* `Papers.arxiv_2502_10912.borel_rightMonoidOp_of_lt`, `borel_rightMonoidOp_of_gt`,
  `shiftedBorel_rightMonoidOp_of_lt`, `shiftedBorel_rightMonoidOp_of_gt`,
  `finite_stab_completeFlag_quotient`, `isLocallyClosed_stab_orbit`: classical $B$ and $B^i$
  monoid actions and Zariski finiteness / local closedness for $S_i$-orbits.

## Source correspondence

Source file: `Sinew.tex` (`arXiv:2502.10912`, Section 5.1):

* `\label{p:stableandnc}`(1): `parabolicSaturation_complexStable`, `prop_stableandnc_complexStable`.
* `\label{p:stableandnc}`(2): `exists_torusNormalized_rep`,
  `parabolicSaturation_noncompactImaginary`, `prop_stableandnc_noncompactImaginary`,
  `stabilizer_swapGL_eq_of_torusNormalized`, `orbitEquiv_swapGL_of_torusNormalized`,
  `prop_stableandnc_noncompactImaginary_of_hasRootType`.

## Formalization notes

See Note 2 under `## Formalization Notes` in `Papers/arxiv_2502_10912/README.md` regarding the
torus-normalization requirement on $v$ in Proposition `\label{p:stableandnc}`(2)
(`prop_stableandnc_noncompactImaginary_arbitrary_v_counterexample`).
-/

public section

namespace Papers.arxiv_2502_10912

open Matrix Matrix.GeneralLinearGroup Module Module.CompleteFlag

/-! ### Proposition `\label{p:stableandnc}`: orbit decompositions and monoid action formulas -/

section PropStableAndNC

variable {K : Type*} [Field K] {n : ℕ}

private lemma mem_sup_center_iff (H : Subgroup (GL (Fin 2) K)) {x : GL (Fin 2) K} :
    x ∈ H ⊔ Subgroup.center (GL (Fin 2) K) ↔
      ∃ h ∈ H, ∃ z ∈ Subgroup.center (GL (Fin 2) K), h * z = x :=
  Subgroup.mem_sup_of_right_le_normalizer_left fun z hz ↦ Subgroup.mem_normalizer_iff.2 fun y ↦ by
    rw [← Subgroup.mem_center_iff.1 hz y, mul_inv_cancel_right]

private lemma center_smul_onePoint [DecidableEq K] {z : GL (Fin 2) K}
    (hz : z ∈ Subgroup.center (GL (Fin 2) K)) (x : OnePoint K) : z • x = x := by
  obtain ⟨u, rfl⟩ :=
    (SetLike.ext_iff.1 (Matrix.GeneralLinearGroup.center_eq_range_scalar (n := Fin 2) (R := K)) z).1
      hz
  cases x with
  | infty =>
    rw [OnePoint.smul_infty_eq_self_iff]
    change Matrix.scalar (Fin 2) (u : K) 1 0 = 0; simp [Matrix.scalar_apply]
  | coe t =>
    rw [OnePoint.smul_some_eq_ite]; change (if Matrix.scalar (Fin 2) (u : K) 1 0 * t +
      Matrix.scalar (Fin 2) (u : K) 1 1 = 0 then _ else _) = _
    simp [Matrix.scalar_apply, u.ne_zero]

private lemma gl2Weyl_smul_infty [DecidableEq K] :
    TauCeti.GL2WeylElement K • (OnePoint.infty : OnePoint K) = ((0 : K) : OnePoint K) :=
  by rw [OnePoint.smul_infty_eq_ite]; simp

private lemma gl2Borel_smul_coe_ne_infty [DecidableEq K] {g : GL (Fin 2) K}
    (hg : g ∈ TauCeti.GL2Borel K) (x : K) : g • (x : OnePoint K) ≠ OnePoint.infty := fun h ↦
  OnePoint.infty_ne_coe x <| ((inv_smul_smul g (x : OnePoint K)).symm.trans (congrArg (g⁻¹ • ·) h)
    |>.trans (OnePoint.smul_infty_eq_self_iff.2 (TauCeti.GL2Borel.mem_iff.1 (inv_mem hg)))).symm

private lemma mk_orbit_left {M : Subgroup (GL (Fin n) K)} {m v q : GL (Fin n) K} (hm : m ∈ M) :
    (m * v * q) • stdCompleteFlag K n ∈ MulAction.orbit M ((v * q) • stdCompleteFlag K n) :=
  ⟨⟨m, hm⟩, by change m • ((v * q) • stdCompleteFlag K n) = _; rw [← mul_smul, mul_assoc]⟩

private lemma mem_orbit_parabolicFiber_of_onePoint [DecidableEq K] {M : Subgroup (GL (Fin n) K)}
    {k : Fin (n - 1)} {v m : GL (Fin n) K} (hm : m ∈ M) {p q : minimalParabolic n K k}
    (h : (Quotient.mk'' (minimalParabolicToGL2 n K k p • (OnePoint.infty : OnePoint K)) :
        MulAction.orbitRel.Quotient (fiberGroup M k v) (OnePoint K)) =
      Quotient.mk'' (minimalParabolicToGL2 n K k q • (OnePoint.infty : OnePoint K))) :
    (m * v * p.1) • stdCompleteFlag K n ∈ MulAction.orbit M ((v * q.1) • stdCompleteFlag K n) :=
  (MulAction.orbit_eq_iff.2 (Quotient.exact' ((same_orbit_parabolicFiber_iff M k v p q).2 h))) ▸
    mk_orbit_left hm

private lemma orbit_parabolic_subset_sat {M : Subgroup (GL (Fin n) K)} {k : Fin (n - 1)}
    {v : GL (Fin n) K} (p : minimalParabolic n K k) :
    MulAction.orbit M ((v * p.1) • stdCompleteFlag K n) ⊆
      parabolicSaturation K k (MulAction.orbit M (v • stdCompleteFlag K n)) :=
  fun _ ⟨m, hm⟩ ↦ (parabolicSaturation_orbit M k v) ▸ ⟨m.1, m.2, p.1, p.2,
    by dsimp only at hm; rw [← hm, Subgroup.smul_def, ← mul_smul, mul_assoc]⟩

private lemma orbit_self_subset_sat {M : Subgroup (GL (Fin n) K)} {k : Fin (n - 1)}
    {v : GL (Fin n) K} : MulAction.orbit M (v • stdCompleteFlag K n) ⊆
      parabolicSaturation K k (MulAction.orbit M (v • stdCompleteFlag K n)) := by
  simpa only [Subgroup.coe_one, mul_one] using
    orbit_parabolic_subset_sat (M := M) (v := v) (1 : minimalParabolic n K k)

private lemma disjoint_orbit_parabolicFiber [DecidableEq K] {M : Subgroup (GL (Fin n) K)}
    {k : Fin (n - 1)} {v : GL (Fin n) K} (p₁ p₂ : minimalParabolic n K k)
    (hne : ∀ A ∈ fiberGroup M k v,
      A • (minimalParabolicToGL2 n K k p₂ • (OnePoint.infty : OnePoint K)) ≠
        minimalParabolicToGL2 n K k p₁ • (OnePoint.infty : OnePoint K)) :
    Disjoint (MulAction.orbit M ((v * p₁.1) • stdCompleteFlag K n))
      (MulAction.orbit M ((v * p₂.1) • stdCompleteFlag K n)) := Set.disjoint_left.2 fun _ h1 h2 ↦
    let ⟨A, hA⟩ := Quotient.exact' ((same_orbit_parabolicFiber_iff M k v p₁ p₂).1
      (Quotient.sound' (MulAction.orbit_eq_iff.1
        ((MulAction.orbit_eq_iff.2 h1).symm.trans (MulAction.orbit_eq_iff.2 h2)))))
    hne A.1 A.2 hA

private lemma mk_orbit_one_of_onePoint [DecidableEq K] {M : Subgroup (GL (Fin n) K)}
    {k : Fin (n - 1)} {v m : GL (Fin n) K} (hm : m ∈ M) (q : minimalParabolic n K k)
    {A : GL (Fin 2) K} (hA : A ∈ fiberGroup M k v)
    (h : A • (OnePoint.infty : OnePoint K) = minimalParabolicToGL2 n K k q • OnePoint.infty) :
    (Quotient.mk'' ((m * v * q.1) • stdCompleteFlag K n) :
        MulAction.orbitRel.Quotient M (CompleteFlag K n (Fin n → K))) =
      Quotient.mk'' (v • stdCompleteFlag K n) := by
  have hqeq := (same_orbit_parabolicFiber_iff M k v q 1).2
    (Quotient.sound' ⟨⟨A, hA⟩, by simpa [Subgroup.smul_def] using h⟩)
  rw [Subgroup.coe_one, mul_one] at hqeq; exact (Quotient.sound' (mk_orbit_left hm)).trans hqeq

private lemma not_isOpen_orbit_of_fixed_onePoint [Infinite K] [DecidableEq K]
    {M : Subgroup (GL (Fin n) K)} {k : Fin (n - 1)} {v : GL (Fin n) K}
    {F' : CompleteFlag K n (Fin n → K)} (p₀ : minimalParabolic n K k)
    (hF' : F' ∈ MulAction.orbit M ((v * p₀.1) • stdCompleteFlag K n))
    (hfix : ∀ A ∈ fiberGroup M k v,
      A • (minimalParabolicToGL2 n K k p₀ • (OnePoint.infty : OnePoint K)) =
        minimalParabolicToGL2 n K k p₀ • (OnePoint.infty : OnePoint K)) :
    ¬ ∃ U : Set (CompleteFlag K n (Fin n → K)), @IsOpen _ (completeFlagZariskiTopology n K) U ∧
        parabolicSaturation K k (MulAction.orbit M (v • stdCompleteFlag K n)) ∩ U =
          MulAction.orbit M F' := by
  let _ := glZariskiTopology n K; let _ := completeFlagZariskiTopology n K
  let _ := AlgebraicGeometry.affineZariskiTopology K (Fin n × Fin n)
  rw [MulAction.orbit_eq_iff.2 hF']; rintro ⟨U, hU, hSU⟩
  let W : Set (GL (Fin n) K) := (fun p ↦ (v * p) • stdCompleteFlag K n) ⁻¹' U
  have hW_eq (p : minimalParabolic n K k) (hpW : p.1 ∈ W) :
      minimalParabolicToGL2 n K k p • (OnePoint.infty : OnePoint K) =
        minimalParabolicToGL2 n K k p₀ • (OnePoint.infty : OnePoint K) := by
    obtain ⟨A, hA⟩ := Quotient.exact' ((same_orbit_parabolicFiber_iff M k v p p₀).1
      (Quotient.sound' (Eq.mp (congrArg ((v * p.1) • stdCompleteFlag K n ∈ ·) hSU)
        ⟨orbit_parabolic_subset_sat p (MulAction.mem_orbit_self _), hpW⟩)))
    dsimp only at hA; rw [← hA, Subgroup.smul_def, hfix A.1 A.2]
  have hcontra (f : MvPolynomial (Fin n × Fin n) K) (g₀ : minimalParabolic n K k)
      (hvan : ∀ p : minimalParabolic n K k, p.1 ∈ W →
        MvPolynomial.eval (fun q ↦ (p.1 : Matrix (Fin n) (Fin n) K) q.1 q.2) f = 0)
      (hne : MvPolynomial.eval (fun q ↦ (g₀.1 : Matrix (Fin n) (Fin n) K) q.1 q.2) f ≠ 0) :
      False := by
    let Z : Set (GL (Fin n) K) := (fun g q ↦ (g : Matrix (Fin n) (Fin n) K) q.1 q.2) ⁻¹'
      MvPolynomial.zeroLocus K (Ideal.span {f})
    obtain ⟨g, hgP, hgW, hgZc⟩ := (isIrreducible_minimalParabolic (K := K) k).isPreirreducible W Zᶜ
      (hU.preimage (by simpa [Function.comp_def, glLeftMulHomeomorph_apply] using
        continuous_smul_stdCompleteFlag.comp (glLeftMulHomeomorph v).continuous))
      ((AlgebraicGeometry.isClosed_affineZariski_zeroLocus _).preimage
        (glZariskiTopology_def (n := n) (K := K) ▸ continuous_induced_dom)).isOpen_compl
      ⟨p₀.1, p₀.2, (hSU.symm ▸ MulAction.mem_orbit_self ((v * p₀.1) • stdCompleteFlag K n)).2⟩
      ⟨g₀.1, g₀.2, fun h ↦ hne (by simpa [Z, MvPolynomial.zeroLocus_span] using h)⟩
    exact hgZc (by simp [Z, MvPolynomial.zeroLocus_span, hvan ⟨g, hgP⟩ hgW])
  let k₀ : Fin n := ⟨k.val, by omega⟩; let k₁ : Fin n := ⟨k.val + 1, by omega⟩
  cases hx : minimalParabolicToGL2 n K k p₀ • (OnePoint.infty : OnePoint K) with
  | infty =>
    refine hcontra (MvPolynomial.X (k₁, k₀)) ⟨swapGL K k, swapGL_mem_minimalParabolic K k⟩
      (fun p hpW ↦ by
        simp only [MvPolynomial.eval_X]
        exact (minimalParabolicToGL2_apply k p 1 0).symm.trans
          (OnePoint.smul_infty_eq_self_iff.1 ((hW_eq p hpW).trans hx)))
      fun h0 ↦ by
        have h2 := minimalParabolicToGL2_apply k ⟨swapGL K k, swapGL_mem_minimalParabolic K k⟩ 1 0
        simp only [MvPolynomial.eval_X] at h0; simp [k₀, k₁, minimalParabolicToGL2_swapGL, h0] at h2
  | coe c =>
    refine hcontra (MvPolynomial.X (k₀, k₀) - MvPolynomial.C c * MvPolynomial.X (k₁, k₀)) 1
      (fun p hpW ↦ ?_) (by simp [Matrix.one_apply, k₀, k₁, Fin.ext_iff])
    have h1 := (hW_eq p hpW).trans hx; rw [OnePoint.smul_infty_eq_ite] at h1
    have h10 : (minimalParabolicToGL2 n K k p : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0 :=
      fun hz ↦ by simp [hz] at h1
    simp only [h10, ↓reduceIte, OnePoint.coe_eq_coe] at h1
    have h00 := minimalParabolicToGL2_apply k p 0 0
    have h10' := minimalParabolicToGL2_apply k p 1 0
    simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at h00 h10'
    simp only [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, k₀, k₁, ← h00, ← h10',
      (div_eq_iff h10).1 h1]; ring

/-- Proposition `\label{p:stableandnc}`(1), orbit decomposition for a complex stable root $k$. -/
theorem parabolicSaturation_complexStable {M : Subgroup (GL (Fin n) K)} {k : Fin (n - 1)}
    {v : GL (Fin n) K} (hcs : HasRootType M k (v • stdCompleteFlag K n) .complexStable) :
    parabolicSaturation K k (MulAction.orbit M (v • stdCompleteFlag K n)) =
      MulAction.orbit M (v • stdCompleteFlag K n) ∪
        MulAction.orbit M ((v * swapGL K k) • stdCompleteFlag K n) ∧
    Disjoint (MulAction.orbit M (v • stdCompleteFlag K n))
      (MulAction.orbit M ((v * swapGL K k) • stdCompleteFlag K n)) := by
  classical
  obtain ⟨hHB, htr⟩ := (hasGL2RootType_complexStable_iff_orbit (fiberGroup M k v)).1 (hcs v rfl)
  let sP : minimalParabolic n K k := ⟨swapGL K k, swapGL_mem_minimalParabolic K k⟩
  have hw0 : minimalParabolicToGL2 n K k sP • (OnePoint.infty : OnePoint K) =
      ((0 : K) : OnePoint K) := by rw [minimalParabolicToGL2_swapGL, gl2Weyl_smul_infty]
  refine ⟨le_antisymm (fun F hF ↦ ?_) (Set.union_subset orbit_self_subset_sat
      (orbit_parabolic_subset_sat sP)), by
    simpa only [Subgroup.coe_one, mul_one] using disjoint_orbit_parabolicFiber (M := M) (v := v)
      1 sP fun A hA h ↦ gl2Borel_smul_coe_ne_infty (hHB hA) 0 (by simpa [hw0] using h)⟩
  rw [parabolicSaturation_orbit] at hF; obtain ⟨m, hm, p, hp, rfl⟩ := hF
  cases hx : minimalParabolicToGL2 n K k ⟨p, hp⟩ • (OnePoint.infty : OnePoint K) with
  | infty =>
    left; simpa only [Subgroup.coe_one, mul_one] using mem_orbit_parabolicFiber_of_onePoint
      (v := v) hm (p := ⟨p, hp⟩) (q := 1) (by rw [hx, map_one, one_smul])
  | coe c =>
    right; obtain ⟨h, hh, h0c⟩ := htr 0 c
    exact mem_orbit_parabolicFiber_of_onePoint (v := v) hm (p := ⟨p, hp⟩) (q := sP)
      (Quotient.sound' ⟨⟨h, hh⟩, by dsimp only; rw [hw0, hx, Subgroup.smul_def, h0c]⟩)

variable (K)

/-- Canonical Cayley transform $u_k \in P_k$ lifting
$\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$. -/
def cayleyGL (k : Fin (n - 1)) : GL (Fin n) K :=
  (gl2ToMinimalParabolic n K k (gl2LowerUnitriangular K 1) : GL (Fin n) K)

/-- `cayleyGL K k` lies in `minimalParabolic n K k`. -/
theorem cayleyGL_mem_minimalParabolic (k : Fin (n - 1)) : cayleyGL K k ∈ minimalParabolic n K k :=
  (gl2ToMinimalParabolic n K k (gl2LowerUnitriangular K 1)).2

/-- `minimalParabolicToGL2 n K k` sends `cayleyGL K k` to `gl2LowerUnitriangular K 1`. -/
@[simp, grind =] theorem minimalParabolicToGL2_cayleyGL (k : Fin (n - 1)) :
    minimalParabolicToGL2 n K k ⟨cayleyGL K k, cayleyGL_mem_minimalParabolic K k⟩ =
      gl2LowerUnitriangular K 1 :=
  minimalParabolicToGL2_gl2ToMinimalParabolic k (gl2LowerUnitriangular K 1)

variable {K}

/-- Frame normalization for a noncompact imaginary root over an infinite field:
$\exists v,\; v \cdot \mathcal{E} = F \wedge \mathrm{fiberGroup}\;M\;k\;v \sqcup Z = T_2(K)$. -/
theorem exists_torusNormalized_rep [Infinite K] {M : Subgroup (GL (Fin n) K)} {k : Fin (n - 1)}
    {F : CompleteFlag K n (Fin n → K)} (hnci : HasRootType M k F .noncompactImaginary) :
    ∃ v : GL (Fin n) K, v • stdCompleteFlag K n = F ∧
      fiberGroup M k v ⊔ Subgroup.center (GL (Fin 2) K) = gl2DiagTorus K := by
  classical
  obtain ⟨v₀, hv₀⟩ := exists_gl_smul_stdCompleteFlag F
  obtain ⟨hHB, p, hpfix, hptr⟩ :=
    (hasGL2RootType_noncompactImaginary_iff_orbit (fiberGroup M k v₀)).1 (hnci v₀ hv₀)
  let bp : minimalParabolic n K k := gl2ToMinimalParabolic n K k (upperRightHom p)
  have hbfix : bp.1 • stdCompleteFlag K n = stdCompleteFlag K n := MulAction.mem_stabilizer_iff.1
    ((stabilizer_stdCompleteFlag K n).symm ▸ (minimalParabolicToGL2_mem_gl2Borel_iff k bp).1
      (by simp [bp]))
  refine ⟨v₀ * bp.1, by rw [mul_smul, hbfix, hv₀], ?_⟩
  rw [fiberGroup_conj_of_mem_minimalParabolic (v := v₀) (one_mem M) bp (by simp), map_inv,
    minimalParabolicToGL2_gl2ToMinimalParabolic k _,
    inv_eq_of_mul_eq_one_right (by rw [← (upperRightHom (R := K)).map_add_eq_mul, add_neg_cancel,
      (upperRightHom (R := K)).map_zero_eq_one])]
  exact gl2DiagTorus_eq_of_fix_infty_and_point hHB hpfix hptr

/-- Proposition `\label{p:stableandnc}`(2), orbit decomposition for a torus-normalized frame $v$. -/
theorem parabolicSaturation_noncompactImaginary {M : Subgroup (GL (Fin n) K)} {k : Fin (n - 1)}
    {v : GL (Fin n) K} (hT : fiberGroup M k v ⊔ Subgroup.center (GL (Fin 2) K) = gl2DiagTorus K) :
    let O₁ := MulAction.orbit M (v • stdCompleteFlag K n)
    let O₂ := MulAction.orbit M ((v * swapGL K k) • stdCompleteFlag K n)
    let O₃ := MulAction.orbit M ((v * cayleyGL K k) • stdCompleteFlag K n)
    parabolicSaturation K k O₁ = O₁ ∪ O₂ ∪ O₃ ∧
      Disjoint O₁ O₂ ∧ Disjoint O₁ O₃ ∧ Disjoint O₂ O₃ := by
  classical
  have hH_le : fiberGroup M k v ≤ gl2DiagTorus K := le_sup_left.trans hT.le
  let sP : minimalParabolic n K k := ⟨swapGL K k, swapGL_mem_minimalParabolic K k⟩
  let uP : minimalParabolic n K k := ⟨cayleyGL K k, cayleyGL_mem_minimalParabolic K k⟩
  have hw0 : minimalParabolicToGL2 n K k sP • (OnePoint.infty : OnePoint K) =
      ((0 : K) : OnePoint K) := by rw [minimalParabolicToGL2_swapGL, gl2Weyl_smul_infty]
  have hu1 : minimalParabolicToGL2 n K k uP • (OnePoint.infty : OnePoint K) =
      ((1 : K) : OnePoint K) :=
    by rw [minimalParabolicToGL2_cayleyGL, gl2LowerUnitriangular_one_smul_infty]
  refine ⟨le_antisymm (fun F hF ↦ ?_) (Set.union_subset (Set.union_subset orbit_self_subset_sat
      (orbit_parabolic_subset_sat sP)) (orbit_parabolic_subset_sat uP)), by
    simpa only [Subgroup.coe_one, mul_one] using disjoint_orbit_parabolicFiber (M := M) (v := v)
      1 sP fun A hA h ↦ OnePoint.infty_ne_coe (0 : K) <| by
        rw [hw0, map_one, one_smul, (mem_gl2DiagTorus_iff_fix_infty_zero.1 (hH_le hA)).2] at h
        exact h.symm, by
    simpa only [Subgroup.coe_one, mul_one] using disjoint_orbit_parabolicFiber (M := M) (v := v)
      1 uP fun A hA h ↦ gl2Borel_smul_coe_ne_infty (gl2DiagTorus_le_gl2Borel K (hH_le hA)) 1
        (by simpa [hu1] using h),
    disjoint_orbit_parabolicFiber (M := M) (v := v) sP uP fun A hA h ↦ by
      rw [hw0, hu1] at h; exact one_ne_zero (OnePoint.coe_eq_coe.1
        (smul_left_cancel A (h.trans (mem_gl2DiagTorus_iff_fix_infty_zero.1 (hH_le hA)).2.symm)))⟩
  rw [parabolicSaturation_orbit] at hF; obtain ⟨m, hm, p, hp, rfl⟩ := hF
  cases hx : minimalParabolicToGL2 n K k ⟨p, hp⟩ • (OnePoint.infty : OnePoint K) with
  | infty =>
    left; left; simpa only [Subgroup.coe_one, mul_one] using
      mem_orbit_parabolicFiber_of_onePoint (v := v) hm (p := ⟨p, hp⟩) (q := 1)
        (by rw [hx, map_one, one_smul])
  | coe c =>
    by_cases hc : c = 0
    · left; right; exact mem_orbit_parabolicFiber_of_onePoint (v := v) hm (p := ⟨p, hp⟩) (q := sP)
        (by rw [hx, hc, hw0])
    · right; obtain ⟨h, hh, -, h1c⟩ := gl2DiagTorus_trans_nz hT.ge one_ne_zero hc
      exact mem_orbit_parabolicFiber_of_onePoint (v := v) hm (p := ⟨p, hp⟩) (q := uP)
        (Quotient.sound' ⟨⟨h, hh⟩, by dsimp only; rw [hu1, hx, Subgroup.smul_def, h1c]⟩)

/-- Any $p \in P_k$ with nonzero first column in its Levi block lands in the `cayleyGL K k` orbit
for a torus-normalized noncompact imaginary frame $v$. -/
theorem orbit_eq_cayleyGL_of_entries_ne_zero {M : Subgroup (GL (Fin n) K)} {k : Fin (n - 1)}
    {v : GL (Fin n) K} (hT : fiberGroup M k v ⊔ Subgroup.center (GL (Fin 2) K) = gl2DiagTorus K)
    (p : minimalParabolic n K k)
    (h00 : (minimalParabolicToGL2 n K k p : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0)
    (h10 : (minimalParabolicToGL2 n K k p : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0) :
    (Quotient.mk'' ((v * p.1) • stdCompleteFlag K n) :
        MulAction.orbitRel.Quotient M (CompleteFlag K n (Fin n → K))) =
      Quotient.mk'' ((v * cayleyGL K k) • stdCompleteFlag K n) := by
  classical
  obtain ⟨h, hh, -, h1c⟩ := gl2DiagTorus_trans_nz hT.ge one_ne_zero (div_ne_zero h00 h10)
  refine (same_orbit_parabolicFiber_iff M k v p ⟨cayleyGL K k, cayleyGL_mem_minimalParabolic K k⟩).2
    (Quotient.sound' ⟨⟨h, hh⟩, ?_⟩)
  change h • (minimalParabolicToGL2 n K k ⟨cayleyGL K k, _⟩ • (OnePoint.infty : OnePoint K)) = _
  rw [minimalParabolicToGL2_cayleyGL, gl2LowerUnitriangular_one_smul_infty, h1c,
    OnePoint.smul_infty_eq_ite]; simp only [h10, ↓reduceIte]

variable [Infinite K] {M : Subgroup (GL (Fin n) K)}
  (hM : @IsIrreducible (GL (Fin n) K) (glZariskiTopology n K) (M : Set (GL (Fin n) K)))
  (hfin : Finite (MulAction.orbitRel.Quotient M (CompleteFlag K n (Fin n → K))))
  (hlc : ∀ F : CompleteFlag K n (Fin n → K),
    @IsLocallyClosed (CompleteFlag K n (Fin n → K)) (completeFlagZariskiTopology n K)
      (MulAction.orbit M F))

/-- Proposition `\label{p:stableandnc}`(1): for a complex stable root $k$,
$m(s_k) * Q = M \cdot (v s_k \cdot \mathcal{E})$. -/
theorem prop_stableandnc_complexStable {k : Fin (n - 1)} {v : GL (Fin n) K}
    (hcs : HasRootType M k (v • stdCompleteFlag K n) .complexStable) :
    rightMonoidOp hM hfin hlc k (Quotient.mk'' (v • stdCompleteFlag K n)) =
      Quotient.mk'' ((v * swapGL K k) • stdCompleteFlag K n) := by
  classical
  obtain ⟨hS, _⟩ := parabolicSaturation_complexStable hcs
  obtain ⟨F', hF'm, hF'eq, hF'o, _⟩ := rightMonoidOp_mk_spec hM hfin hlc k (v • stdCompleteFlag K n)
  rw [hF'eq]; rw [hS] at hF'm; rcases hF'm with h1 | h2
  · exact (not_isOpen_orbit_of_fixed_onePoint (M := M) (v := v) (1 : minimalParabolic n K k)
      (by simpa only [Subgroup.coe_one, mul_one] using h1) (fun A hA ↦ by
        rw [map_one, one_smul]
        exact OnePoint.smul_infty_eq_self_iff.2 (TauCeti.GL2Borel.mem_iff.1 ((hcs v rfl).2 hA)))
      hF'o).elim
  · exact Quotient.sound' h2

/-- Complex unstable action: if $k$ is complex unstable for $Q$, then $m(s_k) * Q = Q$. -/
theorem prop_complexUnstable_rightMonoidOp {k : Fin (n - 1)} {v : GL (Fin n) K}
    (hcu : HasRootType M k (v • stdCompleteFlag K n) .complexUnstable) :
    rightMonoidOp hM hfin hlc k (Quotient.mk'' (v • stdCompleteFlag K n)) =
      Quotient.mk'' (v • stdCompleteFlag K n) := by
  classical
  obtain ⟨p, hpfix, hptr⟩ :=
    (hasGL2RootType_complexUnstable_iff_orbit (fiberGroup M k v)).1 (hcu v rfl)
  obtain ⟨F', hF'm, hF'eq, hF'o, _⟩ := rightMonoidOp_mk_spec hM hfin hlc k (v • stdCompleteFlag K n)
  rw [hF'eq]; rw [parabolicSaturation_orbit] at hF'm; obtain ⟨m, hm, q, hq, rfl⟩ := hF'm
  by_cases hqp : minimalParabolicToGL2 n K k ⟨q, hq⟩ • (OnePoint.infty : OnePoint K) = p
  · exact (not_isOpen_orbit_of_fixed_onePoint (M := M) (v := v) ⟨q, hq⟩ (mk_orbit_left hm)
      (fun A hA ↦ hqp ▸ hpfix A hA) hF'o).elim
  · obtain ⟨A, hA, hAeq⟩ := hptr OnePoint.infty _ (by simp) hqp
    exact mk_orbit_one_of_onePoint hm ⟨q, hq⟩ hA hAeq

/-- Compact imaginary action: if $k$ is compact imaginary for $Q$, then $m(s_k) * Q = Q$. -/
theorem prop_compactImaginary_rightMonoidOp {k : Fin (n - 1)} {v : GL (Fin n) K}
    (hci : HasRootType M k (v • stdCompleteFlag K n) .compactImaginary) :
    rightMonoidOp hM hfin hlc k (Quotient.mk'' (v • stdCompleteFlag K n)) =
      Quotient.mk'' (v • stdCompleteFlag K n) := by
  classical
  obtain ⟨F', hF'm, hF'eq, -, -⟩ := rightMonoidOp_mk_spec hM hfin hlc k (v • stdCompleteFlag K n)
  rw [hF'eq]; rw [parabolicSaturation_orbit] at hF'm; obtain ⟨m, hm, q, hq, rfl⟩ := hF'm
  obtain ⟨A, hA, z, hz, hAz⟩ := (mem_sup_center_iff (fiberGroup M k v)).1
    (Eq.mp (congrArg (minimalParabolicToGL2 n K k ⟨q, hq⟩ ∈ ·) (hci v rfl).symm)
      (Subgroup.mem_top _))
  exact mk_orbit_one_of_onePoint hm ⟨q, hq⟩ hA (by rw [← hAz, mul_smul, center_smul_onePoint hz])

/-- Proposition `\label{p:stableandnc}`(2): for a torus-normalized noncompact imaginary frame $v$,
$m(s_k) * Q = M \cdot (v u_k \cdot \mathcal{E})$. -/
theorem prop_stableandnc_noncompactImaginary {k : Fin (n - 1)} {v : GL (Fin n) K}
    (hT : fiberGroup M k v ⊔ Subgroup.center (GL (Fin 2) K) = gl2DiagTorus K) :
    rightMonoidOp hM hfin hlc k (Quotient.mk'' (v • stdCompleteFlag K n)) =
      Quotient.mk'' ((v * cayleyGL K k) • stdCompleteFlag K n) := by
  classical
  have hH_le : fiberGroup M k v ≤ gl2DiagTorus K := le_sup_left.trans hT.le
  obtain ⟨hS, -, -, -⟩ := parabolicSaturation_noncompactImaginary hT
  obtain ⟨F', hF'm, hF'eq, hF'o, _⟩ := rightMonoidOp_mk_spec hM hfin hlc k (v • stdCompleteFlag K n)
  rw [hF'eq]; rw [hS] at hF'm; rcases hF'm with (h1 | h2) | h3
  · exact (not_isOpen_orbit_of_fixed_onePoint (M := M) (v := v) (1 : minimalParabolic n K k)
      (by simpa only [Subgroup.coe_one, mul_one] using h1) (fun A hA ↦ by
        rw [map_one, one_smul]; exact (mem_gl2DiagTorus_iff_fix_infty_zero.1 (hH_le hA)).1)
      hF'o).elim
  · exact (not_isOpen_orbit_of_fixed_onePoint (M := M) (v := v)
      ⟨swapGL K k, swapGL_mem_minimalParabolic K k⟩ h2 (fun A hA ↦ by
        rw [minimalParabolicToGL2_swapGL, gl2Weyl_smul_infty]
        exact (mem_gl2DiagTorus_iff_fix_infty_zero.1 (hH_le hA)).2) hF'o).elim
  · exact Quotient.sound' h3

end PropStableAndNC

section PropStableAndNCStabilizer

variable {K : Type*} [Field K] {n : ℕ}

/-- Proposition `\label{p:stableandnc}`(2), dimension/stabilizer clause: for a torus-normalized
noncompact imaginary frame $v$, $M$-stabilizers of $v \cdot \mathcal{E}$ and
$v s_k \cdot \mathcal{E}$ coincide, witnessing $\dim Q = \dim(M \cdot v s_k \cdot \mathcal{E})$. -/
theorem stabilizer_swapGL_eq_of_torusNormalized {M : Subgroup (GL (Fin n) K)} {k : Fin (n - 1)}
    {v : GL (Fin n) K} (hT : fiberGroup M k v ⊔ Subgroup.center (GL (Fin 2) K) = gl2DiagTorus K) :
    MulAction.stabilizer M (v • stdCompleteFlag K n) =
      MulAction.stabilizer M ((v * swapGL K k) • stdCompleteFlag K n) := by
  classical
  have hH_le : fiberGroup M k v ≤ gl2DiagTorus K := le_sup_left.trans hT.le
  let sP : minimalParabolic n K k := ⟨swapGL K k, swapGL_mem_minimalParabolic K k⟩
  have hconj (m : M) : (m.1 • (v • stdCompleteFlag K n) = v • stdCompleteFlag K n) ↔
      (m.1 • ((v * swapGL K k) • stdCompleteFlag K n) =
        (v * swapGL K k) • stdCompleteFlag K n) := by
    have hv_iff (g : GL (Fin n) K) :
        m.1 • (g • stdCompleteFlag K n) = g • stdCompleteFlag K n ↔
          g⁻¹ * m.1 * g ∈ TauCeti.upperTriangularGroup (Fin n) K := by
      rw [← mul_smul, ← stabilizer_stdCompleteFlag, MulAction.mem_stabilizer_iff]
      exact ⟨fun h ↦ by rw [mul_assoc, mul_smul, h, inv_smul_smul], fun h ↦ by
        have h1 := congrArg (g • ·) h
        rwa [← mul_smul, show g * (g⁻¹ * m.1 * g) = m.1 * g by group] at h1⟩
    rw [hv_iff v, hv_iff (v * swapGL K k)]
    have hdiag_norm (A : GL (Fin 2) K) (hA : A ∈ gl2DiagTorus K) :
        (TauCeti.GL2WeylElement K)⁻¹ * A * TauCeti.GL2WeylElement K ∈ gl2DiagTorus K := by
      have hw_inv : (TauCeti.GL2WeylElement K)⁻¹ = TauCeti.GL2WeylElement K :=
        inv_eq_of_mul_eq_one_right (TauCeti.gl2WeylElement_mul_self K)
      have hw0' : TauCeti.GL2WeylElement K • ((0 : K) : OnePoint K) = OnePoint.infty := by
        rw [OnePoint.smul_some_eq_ite]; simp
      have hfix := mem_gl2DiagTorus_iff_fix_infty_zero.1 hA
      rw [hw_inv]
      refine mem_gl2DiagTorus_iff_fix_infty_zero.2 ⟨?_, ?_⟩
      · rw [mul_smul, mul_smul, gl2Weyl_smul_infty, hfix.2, hw0']
      · rw [mul_smul, mul_smul, hw0', hfix.1, gl2Weyl_smul_infty]
    constructor <;> intro hmB
    · have hp : v⁻¹ * m.1 * v ∈ minimalParabolic n K k :=
        upperTriangularGroup_le_minimalParabolic n K k hmB
      let q : minimalParabolic n K k := ⟨v⁻¹ * m.1 * v, hp⟩
      have hA : minimalParabolicToGL2 n K k q ∈ fiberGroup M k v :=
        mem_fiberGroup_iff.2 ⟨q, by simp [q, mul_assoc], rfl⟩
      have hp' : (v * swapGL K k)⁻¹ * m.1 * (v * swapGL K k) =
          (sP⁻¹ * q * sP : minimalParabolic n K k).1 := by
        simp [sP, q, mul_assoc]
      rw [hp', ← minimalParabolicToGL2_mem_gl2Borel_iff]
      simp only [map_mul, map_inv, sP, minimalParabolicToGL2_swapGL]
      exact gl2DiagTorus_le_gl2Borel K (hdiag_norm _ (hH_le hA))
    · have hp : (v * swapGL K k)⁻¹ * m.1 * (v * swapGL K k) ∈ minimalParabolic n K k :=
        upperTriangularGroup_le_minimalParabolic n K k hmB
      let q : minimalParabolic n K k := ⟨v⁻¹ * m.1 * v, by
        have hp' : (v * swapGL K k)⁻¹ * m.1 * (v * swapGL K k) =
            (swapGL K k)⁻¹ * (v⁻¹ * m.1 * v) * swapGL K k := by group
        rw [hp'] at hp
        simpa [mul_assoc] using mul_mem (mul_mem (swapGL_mem_minimalParabolic K k) hp)
          (inv_mem (swapGL_mem_minimalParabolic K k))⟩
      have hA : minimalParabolicToGL2 n K k q ∈ fiberGroup M k v :=
        mem_fiberGroup_iff.2 ⟨q, by simp [q, mul_assoc], rfl⟩
      change q.1 ∈ TauCeti.upperTriangularGroup (Fin n) K
      rw [← minimalParabolicToGL2_mem_gl2Borel_iff]
      exact gl2DiagTorus_le_gl2Borel K (hH_le hA)
  ext m; exact hconj m

/-- Induced $M$-equivariant bijection between the orbits $Q = M \cdot (v \cdot \mathcal{E})$ and
$M \cdot (v s_k \cdot \mathcal{E})$ for a torus-normalized noncompact imaginary frame $v$. -/
noncomputable def orbitEquiv_swapGL_of_torusNormalized {M : Subgroup (GL (Fin n) K)}
    {k : Fin (n - 1)} {v : GL (Fin n) K}
    (hT : fiberGroup M k v ⊔ Subgroup.center (GL (Fin 2) K) = gl2DiagTorus K) :
    MulAction.orbit M (v • stdCompleteFlag K n) ≃
      MulAction.orbit M ((v * swapGL K k) • stdCompleteFlag K n) :=
  Equiv.ofBijective
    (fun F ↦ ⟨(Classical.choose F.2) • ((v * swapGL K k) • stdCompleteFlag K n),
      ⟨Classical.choose F.2, rfl⟩⟩)
    ⟨fun F₁ F₂ heq ↦ Subtype.ext <| by
        have h1 : Classical.choose F₁.2 • (v • stdCompleteFlag K n) = F₁.1 :=
          Classical.choose_spec F₁.2
        have h2 : Classical.choose F₂.2 • (v • stdCompleteFlag K n) = F₂.1 :=
          Classical.choose_spec F₂.2
        have hmem : ((Classical.choose F₂.2)⁻¹ * Classical.choose F₁.2) ∈
            MulAction.stabilizer M ((v * swapGL K k) • stdCompleteFlag K n) := by
          rw [MulAction.mem_stabilizer_iff, mul_smul,
            show Classical.choose F₁.2 • ((v * swapGL K k) • stdCompleteFlag K n) =
              Classical.choose F₂.2 • ((v * swapGL K k) • stdCompleteFlag K n) from
                congrArg Subtype.val heq,
            inv_smul_smul]
        rw [← stabilizer_swapGL_eq_of_torusNormalized hT, MulAction.mem_stabilizer_iff, mul_smul,
          inv_smul_eq_iff] at hmem
        exact h1.symm.trans (hmem.trans h2),
      fun G ↦ by
        obtain ⟨m, hm⟩ := G.2
        let hex : ∃ m' : M, m' • (v • stdCompleteFlag K n) = m • (v • stdCompleteFlag K n) :=
          ⟨m, rfl⟩
        refine ⟨⟨m • (v • stdCompleteFlag K n), hex⟩, Subtype.ext ?_⟩
        have hm' : ((Classical.choose hex)⁻¹ * m) ∈
            MulAction.stabilizer M (v • stdCompleteFlag K n) := by
          rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
          exact (Classical.choose_spec hex).symm
        rw [stabilizer_swapGL_eq_of_torusNormalized hT, MulAction.mem_stabilizer_iff, mul_smul,
          inv_smul_eq_iff] at hm'
        exact hm'.symm.trans hm⟩

/-- Combined Proposition `\label{p:stableandnc}`(2) directly under
`HasRootType M k F .noncompactImaginary`: there exists a torus-normalized representative $v$ of
$F$ yielding the disjoint 3-orbit fiber decomposition, open-orbit formula
$m(s_k) * Q = M \cdot (v u_k \cdot \mathcal{E})$, and equal stabilizers/orbits for $Q$ and
$M \cdot (v s_k \cdot \mathcal{E})$. -/
theorem prop_stableandnc_noncompactImaginary_of_hasRootType [Infinite K]
    {M : Subgroup (GL (Fin n) K)}
    (hM : @IsIrreducible (GL (Fin n) K) (glZariskiTopology n K) (M : Set (GL (Fin n) K)))
    (hfin : Finite (MulAction.orbitRel.Quotient M (CompleteFlag K n (Fin n → K))))
    (hlc : ∀ F : CompleteFlag K n (Fin n → K),
      @IsLocallyClosed (CompleteFlag K n (Fin n → K)) (completeFlagZariskiTopology n K)
        (MulAction.orbit M F))
    {k : Fin (n - 1)} {F : CompleteFlag K n (Fin n → K)}
    (hnci : HasRootType M k F .noncompactImaginary) :
    ∃ v : GL (Fin n) K, v • stdCompleteFlag K n = F ∧
      fiberGroup M k v ⊔ Subgroup.center (GL (Fin 2) K) = gl2DiagTorus K ∧
      (let O₁ := MulAction.orbit M F
       let O₂ := MulAction.orbit M ((v * swapGL K k) • stdCompleteFlag K n)
       let O₃ := MulAction.orbit M ((v * cayleyGL K k) • stdCompleteFlag K n)
       parabolicSaturation K k O₁ = O₁ ∪ O₂ ∪ O₃ ∧
         Disjoint O₁ O₂ ∧ Disjoint O₁ O₃ ∧ Disjoint O₂ O₃) ∧
      rightMonoidOp hM hfin hlc k (Quotient.mk'' F) =
        Quotient.mk'' ((v * cayleyGL K k) • stdCompleteFlag K n) ∧
      MulAction.stabilizer M F =
        MulAction.stabilizer M ((v * swapGL K k) • stdCompleteFlag K n) ∧
      Nonempty (MulAction.orbit M F ≃
        MulAction.orbit M ((v * swapGL K k) • stdCompleteFlag K n)) := by
  obtain ⟨v, hvF, hT⟩ := exists_torusNormalized_rep hnci
  refine ⟨v, hvF, hT, ?_, ?_, ?_, ⟨hvF ▸ orbitEquiv_swapGL_of_torusNormalized hT⟩⟩
  · simpa only [hvF] using parabolicSaturation_noncompactImaginary hT
  · simpa only [hvF] using prop_stableandnc_noncompactImaginary hM hfin hlc hT
  · simpa only [hvF] using stabilizer_swapGL_eq_of_torusNormalized hT

/-- Counterexample demonstrating that Proposition `\label{p:stableandnc}`(2)'s Cayley-element
formula $m(s_k) * Q = M \cdot (v u_k \cdot \mathcal{E})$ requires $v$ to be torus-normalized
(`fiberGroup M k v ⊔ Z = T_2`): over $\mathbb{C}$ with $n = 2$, $M = T_2$, $k = 0$, and
$v = \bigl(\begin{smallmatrix} 1 & -1 \\ 0 & 1 \end{smallmatrix}\bigr)$, the flag
$F = v \cdot \mathcal{E} = \mathcal{E}$ has noncompact imaginary root $0$, yet
$(v u_0) \cdot \mathcal{E} = s_0 \cdot \mathcal{E}$ lies in the closed singleton $T_2$-orbit
rather than the unique open $T_2$-orbit. -/
theorem prop_stableandnc_noncompactImaginary_arbitrary_v_counterexample :
    let M : Subgroup (GL (Fin 2) ℂ) := TauCeti.diagonalTorus ℂ 2
    let k : Fin (2 - 1) := 0
    let v : GL (Fin 2) ℂ := (gl2ToMinimalParabolic 2 ℂ k (upperRightHom (-1)) : GL (Fin 2) ℂ)
    v • stdCompleteFlag ℂ 2 = stdCompleteFlag ℂ 2 ∧
      HasRootType M k (v • stdCompleteFlag ℂ 2) .noncompactImaginary ∧
      (v * cayleyGL ℂ k) • stdCompleteFlag ℂ 2 = swapGL ℂ k • stdCompleteFlag ℂ 2 ∧
      MulAction.orbit M ((v * cayleyGL ℂ k) • stdCompleteFlag ℂ 2) ≠
        MulAction.orbit M (cayleyGL ℂ k • stdCompleteFlag ℂ 2) := by
  classical
  intro M k v
  have hvB : v ∈ TauCeti.upperTriangularGroup (Fin 2) ℂ := by
    rw [← minimalParabolicToGL2_mem_gl2Borel_iff k
        (gl2ToMinimalParabolic 2 ℂ k (upperRightHom (-1))),
      minimalParabolicToGL2_gl2ToMinimalParabolic]
    exact TauCeti.GL2Borel.upperRightHom_mem ℂ (-1)
  have hvfix : v • stdCompleteFlag ℂ 2 = stdCompleteFlag ℂ 2 :=
    MulAction.mem_stabilizer_iff.1 ((stabilizer_stdCompleteFlag ℂ 2).symm ▸ hvB)
  have h1T :
      fiberGroup M k (1 : GL (Fin 2) ℂ) ⊔ Subgroup.center (GL (Fin 2) ℂ) = gl2DiagTorus ℂ := by
    apply le_antisymm
    · refine sup_le (fun A hA' ↦ ?_) ?_
      · obtain ⟨q, hqM, rfl⟩ := mem_fiberGroup_iff.1 hA'
        have hqM' : q.1 ∈ M := by simpa [one_mul, mul_one] using hqM
        rw [mem_gl2DiagTorus_iff]
        intro i j hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · rw [minimalParabolicToGL2_apply]
          simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, ↓reduceIte,
            Nat.add_one_sub_one, Fin.val_eq_zero, one_ne_zero, zero_add]
          exact (TauCeti.mem_diagonalTorus_iff.1 hqM') (i := 0) (j := 1) (by decide)
        · rw [minimalParabolicToGL2_apply]
          simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, one_ne_zero, ↓reduceIte,
            Nat.add_one_sub_one, Fin.val_eq_zero, zero_add]
          exact (TauCeti.mem_diagonalTorus_iff.1 hqM') (i := 1) (j := 0) (by decide)
        · exact absurd rfl hij
      · intro z hz
        obtain ⟨u, rfl⟩ := (SetLike.ext_iff.1
          (Matrix.GeneralLinearGroup.center_eq_range_scalar (n := Fin 2) (R := ℂ)) z).1 hz
        rw [mem_gl2DiagTorus_iff]; intro i j hij
        simp [Matrix.scalar_apply, hij]
    · intro A hA
      refine Subgroup.mem_sup_left (mem_fiberGroup_iff.2 ⟨gl2ToMinimalParabolic 2 ℂ k A, ?_,
        minimalParabolicToGL2_gl2ToMinimalParabolic k A⟩)
      have hdiagA : (gl2ToMinimalParabolic 2 ℂ k A : GL (Fin 2) ℂ) ∈ M := by
        rw [TauCeti.mem_diagonalTorus_iff]
        intro i j hij; fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · have h01 := minimalParabolicToGL2_apply k (gl2ToMinimalParabolic 2 ℂ k A) 0 1
          rw [minimalParabolicToGL2_gl2ToMinimalParabolic] at h01
          exact h01.symm.trans (mem_gl2DiagTorus_iff.1 hA (i := 0) (j := 1) (by decide))
        · have h10 := minimalParabolicToGL2_apply k (gl2ToMinimalParabolic 2 ℂ k A) 1 0
          rw [minimalParabolicToGL2_gl2ToMinimalParabolic] at h10
          exact h10.symm.trans (mem_gl2DiagTorus_iff.1 hA (i := 1) (j := 0) (by decide))
        · exact absurd rfl hij
      simpa [one_mul, mul_one] using hdiagA
  have hnci_id : HasGL2RootType (fiberGroup M k (1 : GL (Fin 2) ℂ)) .noncompactImaginary := by
    refine ⟨⟨1, ?_, ?_⟩, fun A hA ↦ gl2DiagTorus_le_gl2Borel ℂ (h1T ▸ Subgroup.mem_sup_left hA)⟩
    · rw [h1T]; intro x hx; exact Subgroup.mem_map.2 ⟨x, hx, by simp⟩
    · rw [h1T, gl2DiagTorusNormalizer_def]
      rintro _ ⟨x, hx, rfl⟩; simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        inv_one, mul_one, one_mul]; exact Subgroup.mem_sup_left hx
  have hnci1 : HasRootType M k (v • stdCompleteFlag ℂ 2) .noncompactImaginary :=
    hasRootType_iff_exists.2 ⟨1, by simpa using hvfix.symm, hnci_id⟩
  have hvc_eq : (v * cayleyGL ℂ k) • stdCompleteFlag ℂ 2 = swapGL ℂ k • stdCompleteFlag ℂ 2 := by
    let sP : minimalParabolic 2 ℂ k := ⟨swapGL ℂ k, swapGL_mem_minimalParabolic ℂ k⟩
    let vP : minimalParabolic 2 ℂ k := gl2ToMinimalParabolic 2 ℂ k (upperRightHom (-1))
    let uP : minimalParabolic 2 ℂ k := ⟨cayleyGL ℂ k, cayleyGL_mem_minimalParabolic ℂ k⟩
    have hinv : (swapGL ℂ k)⁻¹ * (v * cayleyGL ℂ k) ∈ TauCeti.upperTriangularGroup (Fin 2) ℂ := by
      have heq : (swapGL ℂ k)⁻¹ * (v * cayleyGL ℂ k) = (sP⁻¹ * (vP * uP)).1 := rfl
      rw [heq, ← minimalParabolicToGL2_mem_gl2Borel_iff k (sP⁻¹ * (vP * uP)),
        TauCeti.GL2Borel.mem_iff, ← OnePoint.smul_infty_eq_self_iff]
      simp only [map_mul, map_inv, sP, vP, uP, minimalParabolicToGL2_swapGL,
        minimalParabolicToGL2_gl2ToMinimalParabolic, minimalParabolicToGL2_cayleyGL]
      have hw_inv : (TauCeti.GL2WeylElement ℂ)⁻¹ = TauCeti.GL2WeylElement ℂ :=
        inv_eq_of_mul_eq_one_right (TauCeti.gl2WeylElement_mul_self ℂ)
      have hu_smul :
          upperRightHom (-1 : ℂ) • ((1 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
        rw [OnePoint.smul_some_eq_ite]; simp
      have hw_zero : TauCeti.GL2WeylElement ℂ • ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty := by
        rw [OnePoint.smul_some_eq_ite]; simp
      rw [hw_inv, mul_smul, mul_smul, gl2LowerUnitriangular_one_smul_infty, hu_smul, hw_zero]
    have hfix : ((swapGL ℂ k)⁻¹ * (v * cayleyGL ℂ k)) • stdCompleteFlag ℂ 2 =
        stdCompleteFlag ℂ 2 :=
      MulAction.mem_stabilizer_iff.1 ((stabilizer_stdCompleteFlag ℂ 2).symm ▸ hinv)
    calc (v * cayleyGL ℂ k) • stdCompleteFlag ℂ 2
        = swapGL ℂ k • (((swapGL ℂ k)⁻¹ * (v * cayleyGL ℂ k)) • stdCompleteFlag ℂ 2) := by
          rw [← mul_smul, mul_inv_cancel_left]
      _ = swapGL ℂ k • stdCompleteFlag ℂ 2 := by rw [hfix]
  refine ⟨hvfix, hnci1, hvc_eq, fun horb ↦ ?_⟩
  have hmem : (1 * cayleyGL ℂ k) • stdCompleteFlag ℂ 2 ∈
      MulAction.orbit M ((1 * swapGL ℂ k) • stdCompleteFlag ℂ 2) := by
    rw [one_mul (swapGL ℂ k), ← hvc_eq, horb, one_mul]
    exact MulAction.mem_orbit_self _
  have hdisj := (parabolicSaturation_noncompactImaginary h1T).2.2.2
  exact Set.disjoint_left.1 hdisj hmem (MulAction.mem_orbit_self _)

end PropStableAndNCStabilizer

/-! ### Borel specialization ($M = B_n(K)$) -/

section BorelSpecialization

variable {K : Type*} [Field K] {n : ℕ}

private def elemUpperMat (k : Fin (n - 1)) (t : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun r c ↦ if r = c then 1 else if r.val = k.val ∧ c.val = k.val + 1 then t else 0

private lemma elemUpperMat_mul (k : Fin (n - 1)) (a b : K) :
    elemUpperMat k a * elemUpperMat k b = elemUpperMat k (a + b) := by
  let k₀ : Fin n := ⟨k.val, by omega⟩; let k₁ : Fin n := ⟨k.val + 1, by omega⟩
  ext r c; simp only [Matrix.mul_apply]
  by_cases hr : r = k₀
  · subst hr
    have hsub : ∑ m : Fin n, elemUpperMat k a k₀ m * elemUpperMat k b m c =
        ∑ m ∈ ({k₀, k₁} : Finset (Fin n)), elemUpperMat k a k₀ m * elemUpperMat k b m c := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      simp [elemUpperMat, show k₀ ≠ m from Ne.symm hm.1,
        show m.val ≠ k.val + 1 from fun h ↦ hm.2 (Fin.ext h)]
    rw [hsub, Finset.sum_pair (Fin.ne_of_lt (Fin.lt_def.2 (Nat.lt_succ_self k.val)))]
    by_cases hc0 : c = k₀
    · subst hc0; simp [elemUpperMat, Fin.ext_iff, k₀, k₁]
    · by_cases hc1 : c = k₁
      · subst hc1; simp [elemUpperMat, Fin.ext_iff, k₀, k₁, add_comm]
      · simp [elemUpperMat, show k₀ ≠ c from Ne.symm hc0, show k₁ ≠ c from Ne.symm hc1,
          show c.val ≠ k.val + 1 from fun h ↦ hc1 (Fin.ext h), k₀, k₁]
  · rw [Finset.sum_eq_single r]
    · simp [elemUpperMat, show r.val ≠ k.val from fun h ↦ hr (Fin.ext h)]
    · intro m _ hmr
      simp [elemUpperMat, hmr.symm, show r.val ≠ k.val from fun h ↦ hr (Fin.ext h)]
    · exact fun h ↦ (h (Finset.mem_univ r)).elim

private def elemUpperGL (k : Fin (n - 1)) (t : K) : GL (Fin n) K where
  val := elemUpperMat k t
  inv := elemUpperMat k (-t)
  val_inv := by
    rw [elemUpperMat_mul, add_neg_cancel]
    ext r c; rw [Matrix.one_apply]; simp [elemUpperMat]
  inv_val := by
    rw [elemUpperMat_mul, neg_add_cancel]
    ext r c; rw [Matrix.one_apply]; simp [elemUpperMat]

/-- For $B_n(K)$ and $w \in \mathfrak{S}_n$, if $w(k) < w(k + 1)$ then `fiberGroup B_n k (P_w)`
equals `TauCeti.GL2Borel K`. -/
theorem borel_fiberGroup_of_lt (w : Equiv.Perm (Fin n)) (k : Fin (n - 1))
    (hlt : w ⟨k.val, by omega⟩ < w ⟨k.val + 1, by omega⟩) :
    fiberGroup (TauCeti.upperTriangularGroup (Fin n) K) k (TauCeti.permutationGL (k := K) w) =
      TauCeti.GL2Borel K := by
  let k₀ : Fin n := ⟨k.val, by omega⟩; let k₁ : Fin n := ⟨k.val + 1, by omega⟩
  have hconj (g : GL (Fin n) K) (i j : Fin n) :
      ((TauCeti.permutationGL (k := K) w * g * (TauCeti.permutationGL (k := K) w)⁻¹ :
        GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j =
      (g : Matrix (Fin n) (Fin n) K) (w.symm i) (w.symm j) :=
    by simpa [map_inv] using
      TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply (k := K) w⁻¹ g i j
  refine le_antisymm (fun A hA ↦ ?_) fun A hA ↦ ?_
  · obtain ⟨p, hpB, rfl⟩ := mem_fiberGroup_iff.1 hA
    rw [TauCeti.GL2Borel.mem_iff, minimalParabolicToGL2_apply]
    have h0 := TauCeti.UpperTriangularGroup.mem_iff.1 hpB hlt; rw [hconj] at h0; simpa using h0
  · have hdec := congrArg Subtype.val (TauCeti.GL2Borel.eq_torusHom_mul_unipotentHom ⟨A, hA⟩)
    simp only [Subgroup.coe_mul, TauCeti.GL2Borel.coe_torusHom,
      TauCeti.GL2Borel.coe_unipotentHom] at hdec
    rw [show A = _ from hdec]; refine mul_mem ?_ ?_
    · let d : Fin n → Kˣ := fun r ↦ if r.val = k.val then (TauCeti.GL2Borel.diag ⟨A, hA⟩).1
        else if r.val = k.val + 1 then (TauCeti.GL2Borel.diag ⟨A, hA⟩).2 else 1
      have hdiagB (f : Fin n → Kˣ) : TauCeti.diagGL f ∈ TauCeti.upperTriangularGroup (Fin n) K :=
        TauCeti.UpperTriangularGroup.mem_iff.2 fun {r c} hcr ↦ (TauCeti.mem_diagonalTorus_iff.1
          (TauCeti.mem_diagonalTorus_iff_exists_diagGL.2 ⟨f, rfl⟩)) (ne_of_gt hcr)
      exact mem_fiberGroup_iff.2 ⟨⟨TauCeti.diagGL d, upperTriangularGroup_le_minimalParabolic n K k
        (hdiagB d)⟩, by rw [TauCeti.permutationGL_mul_diagGL_mul_inv]; exact hdiagB _,
        Units.ext (Matrix.ext fun i j ↦ by
          rw [minimalParabolicToGL2_apply, TauCeti.GL2Borel.coe_mk]
          fin_cases i <;> fin_cases j <;> simp [d, Fin.ext_iff])⟩
    · set t : K := (((TauCeti.GL2Borel.diag ⟨A, hA⟩).1⁻¹ : Kˣ) : K) *
        (A : Matrix (Fin 2) (Fin 2) K) 0 1
      have hsingle (a b : Fin n) (hab : a ≠ b) (hns : ¬ (k₀ = a ∧ k₁ = b)) :
          (elemUpperGL (K := K) k t : Matrix (Fin n) (Fin n) K) a b = 0 := by
        change elemUpperMat k t a b = 0
        simp only [elemUpperMat, Matrix.of_apply, hab, ↓reduceIte, ite_eq_right_iff]
        rintro ⟨ha, hb⟩; exact (hns ⟨Fin.ext ha.symm, Fin.ext hb.symm⟩).elim
      exact mem_fiberGroup_iff.2 ⟨⟨elemUpperGL k t, upperTriangularGroup_le_minimalParabolic n K k
        (TauCeti.UpperTriangularGroup.mem_iff.2 fun {r c} hcr ↦ hsingle r c
          (ne_of_gt (show c < r from hcr)) fun ⟨h1, h2⟩ ↦ by
            have : c.val < r.val := hcr; simp [Fin.ext_iff, k₀, k₁] at h1 h2; omega)⟩,
        TauCeti.UpperTriangularGroup.mem_iff.2 fun {i j} hji ↦ by
          rw [hconj]; exact hsingle (w.symm i) (w.symm j) (fun h ↦ ne_of_gt (show j < i from hji)
            (w.symm.injective h)) fun ⟨h1, h2⟩ ↦ lt_asymm hlt ((by simpa using congrArg w h1.symm :
              i = w k₀) ▸ (by simpa using congrArg w h2.symm : j = w k₁) ▸ hji),
        Units.ext (Matrix.ext fun i j ↦ by
          rw [minimalParabolicToGL2_apply]
          fin_cases i <;> fin_cases j <;> simp [elemUpperGL, elemUpperMat, upperRightHom,
            Fin.ext_iff])⟩

/-- For $B_n(K)$ and $w \in \mathfrak{S}_n$, if $w(k + 1) < w(k)$ then `fiberGroup B_n k (P_w)`
equals the opposite Borel $s \cdot B_2(K) \cdot s^{-1}$. -/
theorem borel_fiberGroup_of_gt (w : Equiv.Perm (Fin n)) (k : Fin (n - 1))
    (hgt : w ⟨k.val + 1, by omega⟩ < w ⟨k.val, by omega⟩) :
    fiberGroup (TauCeti.upperTriangularGroup (Fin n) K) k (TauCeti.permutationGL (k := K) w) =
      (TauCeti.GL2Borel K).map (MulAut.conj (TauCeti.GL2WeylElement K)).toMonoidHom := by
  let s : Equiv.Perm (Fin n) := Equiv.swap (⟨k.val, by omega⟩ : Fin n) ⟨k.val + 1, by omega⟩
  rw [fiberGroup_conj_of_mem_minimalParabolic (v := TauCeti.permutationGL (k := K) (w * s))
      (one_mem _) ⟨swapGL K k, swapGL_mem_minimalParabolic K k⟩
      (by dsimp only; rw [one_mul, swapGL_def, ← map_mul, mul_assoc, Equiv.swap_mul_self, mul_one]),
    borel_fiberGroup_of_lt (w * s) k (by simpa [s] using hgt), map_inv,
    minimalParabolicToGL2_swapGL, inv_eq_of_mul_eq_one_right (TauCeti.gl2WeylElement_mul_self K)]

private lemma map_conj_one (H : Subgroup (GL (Fin 2) K)) :
    H.map (MulAut.conj (1 : GL (Fin 2) K)).toMonoidHom = H := by ext x; simp

private lemma map_conj_sup_center (H : Subgroup (GL (Fin 2) K)) (g : GL (Fin 2) K) :
    (H ⊔ Subgroup.center (GL (Fin 2) K)).map (MulAut.conj g).toMonoidHom =
      H.map (MulAut.conj g).toMonoidHom ⊔ Subgroup.center (GL (Fin 2) K) := by
  rw [Subgroup.map_sup]; congr 1; ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨by rintro ⟨z, hz, rfl⟩; rwa [Subgroup.mem_center_iff.1 hz g, mul_inv_cancel_right],
    fun hx ↦ ⟨x, hx, by rw [Subgroup.mem_center_iff.1 hx g, mul_inv_cancel_right]⟩⟩

private lemma map_conj_comp (H : Subgroup (GL (Fin 2) K)) (g₁ g₂ : GL (Fin 2) K) :
    (H.map (MulAut.conj g₂).toMonoidHom).map (MulAut.conj g₁).toMonoidHom =
      H.map (MulAut.conj (g₁ * g₂)).toMonoidHom := by
  ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨by rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩; exact ⟨h, hh, by group⟩,
    by rintro ⟨h, hh, rfl⟩; exact ⟨g₂ * h * g₂⁻¹, ⟨h, hh, rfl⟩, by group⟩⟩

private lemma not_opp_gl2Borel_le_gl2Borel :
    ¬ (TauCeti.GL2Borel K).map (MulAut.conj (TauCeti.GL2WeylElement K)).toMonoidHom ≤
      TauCeti.GL2Borel K := fun h ↦ by
  have h10 := TauCeti.GL2Borel.mem_iff.1
    (h ⟨upperRightHom 1, TauCeti.GL2Borel.upperRightHom_mem K 1, rfl⟩)
  simp [MulAut.conj_apply, inv_eq_of_mul_eq_one_right (TauCeti.gl2WeylElement_mul_self K),
    Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, upperRightHom] at h10

/-- Simple root $k$ is **complex stable** for $B_n \cdot (P_w \cdot \mathcal{E})$ iff
$w(k) < w(k + 1)$. -/
theorem borel_hasRootType_complexStable_iff (w : Equiv.Perm (Fin n)) (k : Fin (n - 1)) :
    HasRootType (TauCeti.upperTriangularGroup (Fin n) K) k
      (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) .complexStable ↔
      w ⟨k.val, by omega⟩ < w ⟨k.val + 1, by omega⟩ := by
  refine ⟨fun h ↦ (lt_or_gt_of_ne (w.injective.ne
      (Fin.ne_of_lt (Fin.lt_def.2 (Nat.lt_succ_self k.val)))))
      |>.resolve_right fun hgt ↦ not_opp_gl2Borel_le_gl2Borel (K := K)
        ((borel_fiberGroup_of_gt (K := K) w k hgt ▸
          h (TauCeti.permutationGL (k := K) w) rfl).2),
    fun hlt ↦ hasRootType_iff_exists.2 ⟨TauCeti.permutationGL (k := K) w, rfl, ?_⟩⟩
  rw [borel_fiberGroup_of_lt w k hlt]
  exact ⟨⟨1, by rw [map_conj_one]; exact (gl2Unipotent_le_gl2Borel K).trans le_sup_left,
    by rw [map_conj_one]; exact sup_le le_rfl center_le_gl2Borel⟩, le_rfl⟩

/-- Simple root $k$ is **complex unstable** for $B_n \cdot (P_w \cdot \mathcal{E})$ iff
$w(k + 1) < w(k)$. -/
theorem borel_hasRootType_complexUnstable_iff (w : Equiv.Perm (Fin n)) (k : Fin (n - 1)) :
    HasRootType (TauCeti.upperTriangularGroup (Fin n) K) k
      (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) .complexUnstable ↔
      w ⟨k.val + 1, by omega⟩ < w ⟨k.val, by omega⟩ := by
  refine ⟨fun h ↦ (lt_or_gt_of_ne (w.injective.ne
      (Fin.ne_of_lt (Fin.lt_def.2 (Nat.lt_succ_self k.val)))))
      |>.resolve_left fun hlt ↦
        (borel_fiberGroup_of_lt (K := K) w k hlt ▸
          h (TauCeti.permutationGL (k := K) w) rfl).2 le_rfl,
    fun hgt ↦ hasRootType_iff_exists.2 ⟨TauCeti.permutationGL (k := K) w, rfl, ?_⟩⟩
  rw [borel_fiberGroup_of_gt w k hgt]
  refine ⟨⟨TauCeti.GL2WeylElement K, ?_, ?_⟩, not_opp_gl2Borel_le_gl2Borel (K := K)⟩
  · simp only [← map_conj_sup_center, map_conj_comp, TauCeti.gl2WeylElement_mul_self, map_conj_one]
    exact (gl2Unipotent_le_gl2Borel K).trans le_sup_left
  · simp only [← map_conj_sup_center, map_conj_comp, TauCeti.gl2WeylElement_mul_self, map_conj_one]
    exact sup_le le_rfl center_le_gl2Borel

/-- Coxeter-length criterion for complex stability on $B_n(K) \backslash \mathrm{Fl}_n(K^n)$. -/
theorem borel_hasRootType_complexStable_iff_length_lt (w : Equiv.Perm (Fin n)) (k : Fin (n - 1)) :
    HasRootType (TauCeti.upperTriangularGroup (Fin n) K) k
      (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) .complexStable ↔
      (TauCeti.permCoxeterSystem n).length w < (TauCeti.permCoxeterSystem n).length
        (w * Equiv.swap (⟨k.val, by omega⟩ : Fin n) ⟨k.val + 1, by omega⟩) :=
  (borel_hasRootType_complexStable_iff w k).trans
    (PaperLib.GroupTheory.Perm.permCoxeterSystem_length_lt_mul_swap_iff
      w (i := ⟨k.val, by omega⟩) (j := ⟨k.val + 1, by omega⟩) (Fin.lt_def.2 (by simp))).symm

/-- Coxeter-length criterion for complex instability on $B_n(K) \backslash \mathrm{Fl}_n(K^n)$. -/
theorem borel_hasRootType_complexUnstable_iff_length_gt (w : Equiv.Perm (Fin n)) (k : Fin (n - 1)) :
    HasRootType (TauCeti.upperTriangularGroup (Fin n) K) k
      (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) .complexUnstable ↔
      (TauCeti.permCoxeterSystem n).length
        (w * Equiv.swap (⟨k.val, by omega⟩ : Fin n) ⟨k.val + 1, by omega⟩) <
      (TauCeti.permCoxeterSystem n).length w :=
  (borel_hasRootType_complexUnstable_iff w k).trans
    (PaperLib.GroupTheory.Perm.permCoxeterSystem_length_mul_swap_lt_iff
      w (i := ⟨k.val, by omega⟩) (j := ⟨k.val + 1, by omega⟩) (Fin.lt_def.2 (by simp))).symm

private lemma exists_perm_borel_orbit (F : CompleteFlag K n (Fin n → K)) :
    ∃ w : Equiv.Perm (Fin n), F ∈ MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K)
      (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) :=
  let ⟨w, hw⟩ := Set.mem_iUnion.1 (iUnion_bruhatCell_eq_univ (K := K) (n := n) ▸ Set.mem_univ F)
  ⟨w, bruhatCell_eq_borel_orbit (K := K) w ▸ hw⟩

/-- Finiteness of the Borel orbit space $B_n(K) \backslash \mathrm{Fl}_n(K^n)$. -/
theorem finite_borel_completeFlag_quotient :
    Finite (MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K)
      (CompleteFlag K n (Fin n → K))) := Finite.of_surjective (fun w : Equiv.Perm (Fin n) ↦
    (Quotient.mk'' (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) :
      MulAction.orbitRel.Quotient (TauCeti.upperTriangularGroup (Fin n) K) _)) fun q ↦
    Quotient.inductionOn' q fun F ↦ let ⟨w, hw⟩ := exists_perm_borel_orbit F
      ⟨w, (Quotient.sound' hw).symm⟩

/-- Every $B_n(K)$-orbit on $\mathrm{Fl}_n(K^n)$ is Zariski locally closed. -/
theorem isLocallyClosed_borel_orbit (F : CompleteFlag K n (Fin n → K)) :
    @IsLocallyClosed (CompleteFlag K n (Fin n → K)) (completeFlagZariskiTopology n K)
      (MulAction.orbit (TauCeti.upperTriangularGroup (Fin n) K) F) :=
  let ⟨w, hw⟩ := exists_perm_borel_orbit F
  (MulAction.orbit_eq_iff.2 hw).symm ▸ bruhatCell_eq_borel_orbit (K := K) w ▸
    isLocallyClosed_bruhatCell w

/-- Classical monoid action on $B_n(K) \backslash \mathrm{Fl}_n(K^n)$:
$m(s_k) * C_w = C_{w s_k}$ when $w(k) < w(k + 1)$. -/
theorem borel_rightMonoidOp_of_lt [Infinite K] (w : Equiv.Perm (Fin n)) (k : Fin (n - 1))
    (hlt : w ⟨k.val, by omega⟩ < w ⟨k.val + 1, by omega⟩) :
    rightMonoidOp isIrreducible_upperTriangularGroup finite_borel_completeFlag_quotient
        isLocallyClosed_borel_orbit k
        (Quotient.mk'' (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n)) =
      Quotient.mk'' (TauCeti.permutationGL (k := K) (w * Equiv.swap (⟨k.val, by omega⟩ : Fin n)
        ⟨k.val + 1, by omega⟩) • stdCompleteFlag K n) :=
  (prop_stableandnc_complexStable _ _ _ ((borel_hasRootType_complexStable_iff w k).2 hlt)).trans
    (by rw [swapGL_def, ← map_mul])

/-- Classical monoid action on $B_n(K) \backslash \mathrm{Fl}_n(K^n)$:
$m(s_k) * C_w = C_w$ when $w(k + 1) < w(k)$. -/
theorem borel_rightMonoidOp_of_gt [Infinite K] (w : Equiv.Perm (Fin n)) (k : Fin (n - 1))
    (hgt : w ⟨k.val + 1, by omega⟩ < w ⟨k.val, by omega⟩) :
    rightMonoidOp isIrreducible_upperTriangularGroup finite_borel_completeFlag_quotient
        isLocallyClosed_borel_orbit k
        (Quotient.mk'' (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n)) =
      Quotient.mk'' (TauCeti.permutationGL (k := K) w • stdCompleteFlag K n) :=
  prop_complexUnstable_rightMonoidOp _ _ _ ((borel_hasRootType_complexUnstable_iff w k).2 hgt)

end BorelSpecialization

/-! ### Shifted Borel $B^i$ specialization and $S_i$-orbit topological hypotheses -/

section ShiftedBorelAndStab

variable {K : Type*} [Field K] {n : ℕ}

/-- Over an infinite field, the shifted Borel subgroup $B^i$ is Zariski-irreducible. -/
theorem isIrreducible_shiftedBorel [Infinite K] (i : Fin n) :
    @IsIrreducible (GL (Fin n) K) (glZariskiTopology n K)
      (shiftedBorel K i : Set (GL (Fin n) K)) := by
  rw [shiftedBorel_eq_map_conj]
  exact isIrreducible_conj_subgroup isIrreducible_upperTriangularGroup _

private lemma shiftedBorel_orbit_eq_smul_bruhatCell (i : Fin n) (y : Equiv.Perm (Fin n)) :
    MulAction.orbit (shiftedBorel K i)
        (TauCeti.permutationGL (k := K) (iCycle i * y) • stdCompleteFlag K n) =
      (fun G : CompleteFlag K n (Fin n → K) ↦
        TauCeti.permutationGL (k := K) (iCycle i) • G) '' bruhatCell K y := by
  rw [bruhatCell_eq_borel_orbit]
  ext G; simp only [MulAction.mem_orbit_iff, Set.mem_image]
  constructor
  · rintro ⟨⟨b', hb'⟩, rfl⟩
    rw [shiftedBorel_eq_map_conj, Subgroup.mem_map] at hb'
    obtain ⟨b, hb, rfl⟩ := hb'
    refine ⟨b • (TauCeti.permutationGL (k := K) y • stdCompleteFlag K n), ⟨⟨b, hb⟩, rfl⟩, ?_⟩
    simp only [Subgroup.smul_def, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, ← mul_smul]
    group
  · rintro ⟨_, ⟨⟨b, hb⟩, rfl⟩, rfl⟩
    refine ⟨⟨TauCeti.permutationGL (k := K) (iCycle i) * b *
        (TauCeti.permutationGL (k := K) (iCycle i))⁻¹, ?_⟩, ?_⟩
    · rw [shiftedBorel_eq_map_conj, Subgroup.mem_map]; exact ⟨b, hb, rfl⟩
    · simp only [Subgroup.smul_def, map_mul, ← mul_smul]; group

private lemma exists_perm_shiftedBorel_orbit (i : Fin n) (F : CompleteFlag K n (Fin n → K)) :
    ∃ y : Equiv.Perm (Fin n), F ∈ MulAction.orbit (shiftedBorel K i)
      (TauCeti.permutationGL (k := K) (iCycle i * y) • stdCompleteFlag K n) := by
  obtain ⟨y, hy⟩ :=
    exists_perm_borel_orbit ((TauCeti.permutationGL (k := K) (iCycle i))⁻¹ • F)
  refine ⟨y, ?_⟩
  rw [shiftedBorel_orbit_eq_smul_bruhatCell, bruhatCell_eq_borel_orbit]
  exact ⟨_, hy, by dsimp only; rw [smul_inv_smul]⟩

/-- Finiteness of the shifted Borel orbit space $B^i \backslash \mathrm{Fl}_n(K^n)$. -/
theorem finite_shiftedBorel_completeFlag_quotient (i : Fin n) :
    Finite (MulAction.orbitRel.Quotient (shiftedBorel K i) (CompleteFlag K n (Fin n → K))) :=
  Finite.of_surjective (fun y : Equiv.Perm (Fin n) ↦
    (Quotient.mk'' (TauCeti.permutationGL (k := K) (iCycle i * y) • stdCompleteFlag K n) :
      MulAction.orbitRel.Quotient (shiftedBorel K i) _)) fun q ↦
    Quotient.inductionOn' q fun F ↦ let ⟨y, hy⟩ := exists_perm_shiftedBorel_orbit i F
      ⟨y, (Quotient.sound' hy).symm⟩

/-- Every $B^i$-orbit on $\mathrm{Fl}_n(K^n)$ is Zariski locally closed. -/
theorem isLocallyClosed_shiftedBorel_orbit (i : Fin n) (F : CompleteFlag K n (Fin n → K)) :
    @IsLocallyClosed (CompleteFlag K n (Fin n → K)) (completeFlagZariskiTopology n K)
      (MulAction.orbit (shiftedBorel K i) F) := by
  obtain ⟨y, hy⟩ := exists_perm_shiftedBorel_orbit i F
  rw [MulAction.orbit_eq_iff.2 hy, shiftedBorel_orbit_eq_smul_bruhatCell]
  exact isLocallyClosed_smul_bruhatCell _ y

/-- Conjugation identity
`fiberGroup (shiftedBorel K i) k (P_{\sigma_i y}) = fiberGroup B_n k (P_y)`. -/
theorem shiftedBorel_fiberGroup_eq_borel_fiberGroup (i : Fin n) (y : Equiv.Perm (Fin n))
    (k : Fin (n - 1)) :
    fiberGroup (shiftedBorel K i) k (TauCeti.permutationGL (k := K) (iCycle i * y)) =
      fiberGroup (TauCeti.upperTriangularGroup (Fin n) K) k
        (TauCeti.permutationGL (k := K) y) := by
  ext A
  simp only [mem_fiberGroup_iff, shiftedBorel_eq_map_conj, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine exists_congr fun p ↦ and_congr_left fun _ ↦ ⟨?_, fun hyB ↦ ?_⟩
  · rintro ⟨b, hb, hbeq⟩
    have hmul : TauCeti.permutationGL (k := K) (iCycle i) * b *
        (TauCeti.permutationGL (k := K) (iCycle i))⁻¹ =
        TauCeti.permutationGL (k := K) (iCycle i) *
          (TauCeti.permutationGL (k := K) y * p.1 * (TauCeti.permutationGL (k := K) y)⁻¹) *
          (TauCeti.permutationGL (k := K) (iCycle i))⁻¹ := by
      rw [hbeq, map_mul]; group
    rwa [← mul_left_cancel (mul_right_cancel hmul)]
  · exact ⟨_, hyB, by rw [map_mul]; group⟩

/-- Simple root $k$ is **complex stable** for $B^i \cdot (P_{\sigma_i y} \cdot \mathcal{E})$ iff
$y(k) < y(k + 1)$. -/
theorem shiftedBorel_hasRootType_complexStable_iff (i : Fin n) (y : Equiv.Perm (Fin n))
    (k : Fin (n - 1)) :
    HasRootType (shiftedBorel K i) k
      (TauCeti.permutationGL (k := K) (iCycle i * y) • stdCompleteFlag K n) .complexStable ↔
      y ⟨k.val, by omega⟩ < y ⟨k.val + 1, by omega⟩ := by
  rw [← borel_hasRootType_complexStable_iff (K := K) y k]
  exact ⟨fun h ↦ hasRootType_iff_exists.2 ⟨TauCeti.permutationGL (k := K) y, rfl,
      shiftedBorel_fiberGroup_eq_borel_fiberGroup (K := K) i y k ▸
        h (TauCeti.permutationGL (k := K) (iCycle i * y)) rfl⟩,
    fun h ↦ hasRootType_iff_exists.2 ⟨TauCeti.permutationGL (k := K) (iCycle i * y), rfl,
      (shiftedBorel_fiberGroup_eq_borel_fiberGroup (K := K) i y k).symm ▸
        h (TauCeti.permutationGL (k := K) y) rfl⟩⟩

/-- Simple root $k$ is **complex unstable** for $B^i \cdot (P_{\sigma_i y} \cdot \mathcal{E})$ iff
$y(k + 1) < y(k)$. -/
theorem shiftedBorel_hasRootType_complexUnstable_iff (i : Fin n) (y : Equiv.Perm (Fin n))
    (k : Fin (n - 1)) :
    HasRootType (shiftedBorel K i) k
      (TauCeti.permutationGL (k := K) (iCycle i * y) • stdCompleteFlag K n) .complexUnstable ↔
      y ⟨k.val + 1, by omega⟩ < y ⟨k.val, by omega⟩ := by
  rw [← borel_hasRootType_complexUnstable_iff (K := K) y k]
  exact ⟨fun h ↦ hasRootType_iff_exists.2 ⟨TauCeti.permutationGL (k := K) y, rfl,
      shiftedBorel_fiberGroup_eq_borel_fiberGroup (K := K) i y k ▸
        h (TauCeti.permutationGL (k := K) (iCycle i * y)) rfl⟩,
    fun h ↦ hasRootType_iff_exists.2 ⟨TauCeti.permutationGL (k := K) (iCycle i * y), rfl,
      (shiftedBorel_fiberGroup_eq_borel_fiberGroup (K := K) i y k).symm ▸
        h (TauCeti.permutationGL (k := K) y) rfl⟩⟩

/-- Right monoid action on $B^i \backslash \mathrm{Fl}_n(K^n)$ when $y(k) < y(k + 1)$. -/
theorem shiftedBorel_rightMonoidOp_of_lt [Infinite K] (i : Fin n) (y : Equiv.Perm (Fin n))
    (k : Fin (n - 1)) (hlt : y ⟨k.val, by omega⟩ < y ⟨k.val + 1, by omega⟩) :
    rightMonoidOp (isIrreducible_shiftedBorel i) (finite_shiftedBorel_completeFlag_quotient i)
        (isLocallyClosed_shiftedBorel_orbit i) k
        (Quotient.mk'' (TauCeti.permutationGL (k := K) (iCycle i * y) • stdCompleteFlag K n)) =
      Quotient.mk'' (TauCeti.permutationGL (k := K) (iCycle i * (y * Equiv.swap
        (⟨k.val, by omega⟩ : Fin n) ⟨k.val + 1, by omega⟩)) • stdCompleteFlag K n) :=
  (prop_stableandnc_complexStable _ _ _
    ((shiftedBorel_hasRootType_complexStable_iff i y k).2 hlt)).trans
    (by rw [swapGL_def, ← map_mul, mul_assoc])

/-- Right monoid action on $B^i \backslash \mathrm{Fl}_n(K^n)$ when $y(k + 1) < y(k)$. -/
theorem shiftedBorel_rightMonoidOp_of_gt [Infinite K] (i : Fin n) (y : Equiv.Perm (Fin n))
    (k : Fin (n - 1)) (hgt : y ⟨k.val + 1, by omega⟩ < y ⟨k.val, by omega⟩) :
    rightMonoidOp (isIrreducible_shiftedBorel i) (finite_shiftedBorel_completeFlag_quotient i)
        (isLocallyClosed_shiftedBorel_orbit i) k
        (Quotient.mk'' (TauCeti.permutationGL (k := K) (iCycle i * y) • stdCompleteFlag K n)) =
      Quotient.mk'' (TauCeti.permutationGL (k := K) (iCycle i * y) • stdCompleteFlag K n) :=
  prop_complexUnstable_rightMonoidOp _ _ _
    ((shiftedBorel_hasRootType_complexUnstable_iff i y k).2 hgt)

/-- Finiteness of $S_i \backslash \mathrm{Fl}_n(K^n)$ (`shareshianMapEquiv`). -/
theorem finite_stab_completeFlag_quotient (i : Fin n) :
    Finite (MulAction.orbitRel.Quotient (borelLineStab K i) (CompleteFlag K n (Fin n → K))) :=
  Finite.of_equiv _ (shareshianMapEquiv K i).symm

/-- Every $S_i$-orbit on $\mathrm{Fl}_n(K^n)$ is Zariski locally closed. -/
theorem isLocallyClosed_stab_orbit (i : Fin n) (F : CompleteFlag K n (Fin n → K)) :
    @IsLocallyClosed (CompleteFlag K n (Fin n → K)) (completeFlagZariskiTopology n K)
      (MulAction.orbit (borelLineStab K i) F) := by
  let _ := completeFlagZariskiTopology n K
  rw [stabOrbit_eq_borelOrbit_inter_shiftedBorelOrbit]
  exact (isLocallyClosed_borel_orbit F).inter (isLocallyClosed_shiftedBorel_orbit i F)

end ShiftedBorelAndStab

end Papers.arxiv_2502_10912

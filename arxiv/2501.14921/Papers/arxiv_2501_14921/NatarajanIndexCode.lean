module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliana G. F. Souza, Sueli I. R. Costa,
   "Achieving uniform side information gain with multilevel lattice codes over the ring of
   integers", arXiv:2501.14921 (v1), https://arxiv.org/abs/2501.14921. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14921.CRTLatticeIndexCode

import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Natarajan Lattice Index Coding, Remark 1 Equivalence, and Gain Constants

This module formalizes under standard Lean axioms the Natarajan et al. Chinese Remainder Theorem
lattice index coding scheme summarized in Section III, its Remark 1 identification with the
full-rank ($k = n$) specialization of Construction $\pi_A$ on $\mathbb{Z}^n$, and the numerical
side-information gain bounds cited throughout Juliana G. F. Souza and Sueli I. R. Costa,
*"Achieving uniform side information gain with multilevel lattice codes over the ring of
integers"* (`arXiv:2501.14921v1`):
1. **Natarajan quotient-lattice CRT isomorphism**: `natarajanQuotientEquiv` establishing the
   additive equivalence
   $\prod_{j=1}^r (\Lambda_j / \Lambda') \simeq_+ \Lambda / \Lambda'$
   for pairwise coprime moduli $p_1, \dots, p_r$ and any sublattice $\Lambda \le \mathbb{R}^n$,
   sending $(w_j \bmod \Lambda')_j$ to $(\sum_j w_j) \bmod \Lambda'$ (`natarajanQuotientEquiv_mk`).
2. **Natarajan decoding sublattice and uniform side-information gain**: `natarajanSubcodeLattice`
   ($\Lambda_{S^c} = (\prod_{j \in S} p_j)\Lambda$), its identity with the sublattice sum
   $\sum_{j \in S^c} \Lambda_j$ for nonempty $S^c$, its minimum distance scaling
   $d_{\min}(\Lambda_{S^c}) = (\prod_{j \in S} p_j) d_{\min}(\Lambda)$, side-information rate
   $R_S = \log_2(\prod_{j \in S} p_j)$, and uniform side-information gain
   $20 \log_{10} 2\ \mathrm{dB/bit/dim}$.
3. **Remark 1 full equivalence at $k = n$ and $\Lambda = \mathbb{Z}^n$**: the componentwise
   quotient isomorphism `topQuotientToNatarajanEquiv`, the canonical quotient identification
   `topPiAQuotientEquiv`, and the commutative triangle
   `remark1_crtQuotientEquiv_eq_natarajanQuotientEquiv`.
4. **Numerical gain constants**: certified decimal intervals for $20 \log_{10} 2 \in (6.02, 6.021)$
   and $30 \log_{10} 2 \in (9.03, 9.031)$.

## Main declarations
- Section III (Natarajan scheme): `natarajanQuotientEquiv`, `natarajanQuotientEquiv_mk`,
  `natarajanSubcodeLattice`, `natarajanSubcodeLattice_def`,
  `iSup_natarajanSublattice_compl_eq_natarajanSubcodeLattice`,
  `iSup_natarajanSublattice_compl_sup_common_eq_natarajanSubcodeLattice`,
  `minNorm_natarajanSubcodeLattice`, `sideInfoRate_natarajan`, `sideInfoGain_natarajan`,
  `hasUniformSideInfoGain_natarajan`, `overallSideInfoGain_natarajan`,
  `nonvacuity_natarajan_index_code`.
- Section IV.A (Remark 1 equivalence): `topQuotientToNatarajanEquiv`,
  `topQuotientToNatarajanEquiv_mk`, `topPiAQuotientEquiv`, `topPiAQuotientEquiv_mk`,
  `remark1_crtQuotientEquiv_eq_natarajanQuotientEquiv`, `remark1_crtSideInfoGain_top`.
- Numerical bounds: `logb_ten_two_bounds`, `twenty_logb_ten_two_bounds`,
  `thirty_logb_ten_two_bounds`.

## Source correspondence
Corresponds to `main.tex` (`arXiv:2501.14921v1`), Section III
(equation (4), lines 297–303), Section IV.A Remark 1 (lines 372–374), and the
numerical gain constants cited at lines 303, 390, 428, 498, and 510–515.

## Source discrepancy notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2501_14921
open EuclideanGeometry Function MeasureTheory Metric Module Set Submodule
open scoped BigOperators Pointwise RealInnerProductSpace Topology

private theorem nontrivial_euclideanSpace_of_pos'' {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp ⟨0, hn⟩) h; simp at h0⟩

/-! ### Section III: Natarajan CRT quotient-lattice isomorphism -/
section NatarajanIsomorphism

/-- If pairwise coprime moduli $p_j$ ($j \in T$) all divide an integer $a$, then their product
$\prod_{j \in T} p_j$ divides $a$. -/
private theorem prod_intCast_dvd_of_forall_dvd {r : ℕ} {p : Fin r → ℕ}
    (hp : Pairwise (Nat.Coprime on p)) (T : Finset (Fin r)) {a : ℤ}
    (ha : ∀ j ∈ T, (p j : ℤ) ∣ a) : ((∏ j ∈ T, p j : ℕ) : ℤ) ∣ a := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert j U hjU ih =>
    rw [Finset.prod_insert hjU, Nat.cast_mul]
    have hcop : Nat.Coprime (p j) (∏ k ∈ U, p k) :=
      Nat.Coprime.prod_right fun k hk ↦ hp fun hjk ↦ hjU (hjk ▸ hk)
    have h1 : p j ∣ a.natAbs := Int.natCast_dvd.mp (ha j (Finset.mem_insert_self j U))
    have h2 : (∏ k ∈ U, p k) ∣ a.natAbs :=
      Int.natCast_dvd.mp (ih fun k hk ↦ ha k (Finset.mem_insert_of_mem hk))
    exact Int.natCast_dvd.mpr (by simpa [Nat.cast_mul] using hcop.mul_dvd_of_dvd_of_dvd h1 h2)

/-- For pairwise coprime moduli $p_1, \dots, p_r$, the modulus $p_j$ divides
$x_j m_j - 1$, where $x_j$ is the Bézout coefficient and $m_j = q / p_j$. -/
private theorem intCast_dvd_crtBezoutCoeff_mul_crtMultiplier_sub_one {r : ℕ} {p : Fin r → ℕ}
    (hp : Pairwise (Nat.Coprime on p)) (j : Fin r) :
    (p j : ℤ) ∣ crtBezoutCoeff p j * (crtMultiplier p j : ℤ) - 1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [crtBezoutCoeff_mul_crtMultiplier_self hp j, sub_self]

/-- For pairwise coprime moduli $p_1, \dots, p_r$, the product modulus $q = \prod_j p_j$ divides
$\left(\sum_{j=1}^r x_j m_j\right) - 1$. -/
private theorem prodMod_dvd_sum_crtBezoutCoeff_mul_crtMultiplier_sub_one {r : ℕ} {p : Fin r → ℕ}
    (hp : Pairwise (Nat.Coprime on p)) :
    (prodMod p : ℤ) ∣ (∑ j : Fin r, crtBezoutCoeff p j * (crtMultiplier p j : ℤ)) - 1 := by
  rw [prodMod_def]
  refine prod_intCast_dvd_of_forall_dvd hp Finset.univ fun k _ ↦ ?_
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [Finset.sum_eq_single k]
  · rw [crtBezoutCoeff_mul_crtMultiplier_self hp k, sub_self]
  · intro j _ hjk
    exact crtBezoutCoeff_mul_crtMultiplier_of_ne p hjk.symm
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- The $j$-th component map $\Lambda_j / \Lambda' \to \Lambda / \Lambda'$ induced by inclusion. -/
private noncomputable def natarajanComponentToQuot {r n : ℕ} (p : Fin r → ℕ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (j : Fin r) :
    (natarajanSublattice p Λ j ⧸
      (natarajanCommonSublattice p Λ).submoduleOf (natarajanSublattice p Λ j)) →ₗ[ℤ]
    (Λ ⧸ (natarajanCommonSublattice p Λ).submoduleOf Λ) :=
  Submodule.liftQ ((natarajanCommonSublattice p Λ).submoduleOf (natarajanSublattice p Λ j))
    (((natarajanCommonSublattice p Λ).submoduleOf Λ).mkQ.comp
      (Submodule.inclusion (natarajanSublattice_le p Λ j)))
    (fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hx)

/-- Evaluating `natarajanComponentToQuot` on a quotient class `mk w`. -/
private theorem natarajanComponentToQuot_mk {r n : ℕ} (p : Fin r → ℕ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (j : Fin r) (w : natarajanSublattice p Λ j) :
    natarajanComponentToQuot p Λ j (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk ⟨(w : EuclideanSpace ℝ (Fin n)), natarajanSublattice_le p Λ j w.2⟩ :=
  rfl

/-- For any $x \in \Lambda$, the Bézout-scaled vector $x_j m_j x$ lies in $\Lambda_j = m_j \Lambda$.
-/
theorem crtBezout_smul_mem_natarajanSublattice {r n : ℕ} (p : Fin r → ℕ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (j : Fin r) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Λ) :
    ((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) : ℤ) : ℝ) • x ∈ natarajanSublattice p Λ j := by
  rw [natarajanSublattice_def, Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨crtBezoutCoeff p j • x, Λ.smul_mem (crtBezoutCoeff p j) hx, ?_⟩
  rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, mul_comm]
  push_cast
  rfl

/-- The $j$-th inverse projection $\Lambda / \Lambda' \to \Lambda_j / \Lambda'$ defined by
$x \mapsto x_j m_j x \bmod \Lambda'$. -/
private noncomputable def natarajanQuotToComponent {r n : ℕ} (p : Fin r → ℕ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (j : Fin r) :
    (Λ ⧸ (natarajanCommonSublattice p Λ).submoduleOf Λ) →ₗ[ℤ]
    (natarajanSublattice p Λ j ⧸
      (natarajanCommonSublattice p Λ).submoduleOf (natarajanSublattice p Λ j)) :=
  Submodule.liftQ ((natarajanCommonSublattice p Λ).submoduleOf Λ)
    (((natarajanCommonSublattice p Λ).submoduleOf (natarajanSublattice p Λ j)).mkQ.comp
      ({ toFun := fun x ↦ ⟨((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) : ℤ) : ℝ) • x.1,
          crtBezout_smul_mem_natarajanSublattice p Λ j x.2⟩
         map_add' := fun x y ↦ Subtype.ext (smul_add _ x.1 y.1)
         map_smul' := fun c x ↦ Subtype.ext (by
          change ((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) : ℤ) : ℝ) • (c • x.1) =
            c • (((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) : ℤ) : ℝ) • x.1)
          rw [smul_comm]) } :
        Λ →ₗ[ℤ] natarajanSublattice p Λ j))
    (fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      change ((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) : ℤ) : ℝ) • x.1 ∈
        natarajanCommonSublattice p Λ
      have hx' : x.1 ∈ natarajanCommonSublattice p Λ := hx
      rw [natarajanCommonSublattice_def, Submodule.mem_smul_pointwise_iff_exists] at hx' ⊢
      obtain ⟨y, hy, hxy⟩ := hx'
      refine ⟨(crtBezoutCoeff p j * (crtMultiplier p j : ℤ)) • y, Λ.smul_mem _ hy, ?_⟩
      rw [← hxy, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, smul_smul, mul_comm])

/-- Evaluating `natarajanQuotToComponent` on a quotient class `mk x`. -/
private theorem natarajanQuotToComponent_mk {r n : ℕ} (p : Fin r → ℕ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (j : Fin r) (x : Λ) :
    natarajanQuotToComponent p Λ j (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        ⟨((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) : ℤ) : ℝ) • x.1,
          crtBezout_smul_mem_natarajanSublattice p Λ j x.2⟩ := rfl

/-- Chinese Remainder Theorem quotient-lattice isomorphism for the Natarajan et al. lattice index
coding scheme:
$\prod_{j=1}^r (\Lambda_j / \Lambda') \simeq_+ \Lambda / \Lambda'$,
where $\Lambda_j = (q / p_j)\Lambda$ and $\Lambda' = q\Lambda$. -/
noncomputable def natarajanQuotientEquiv {r n : ℕ} {p : Fin r → ℕ}
    (hp : Pairwise (Nat.Coprime on p)) (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    (∀ j : Fin r, natarajanSublattice p Λ j ⧸
      (natarajanCommonSublattice p Λ).submoduleOf (natarajanSublattice p Λ j)) ≃+
    (Λ ⧸ (natarajanCommonSublattice p Λ).submoduleOf Λ) where
  toFun q := ∑ j : Fin r, natarajanComponentToQuot p Λ j (q j)
  invFun q j := natarajanQuotToComponent p Λ j q
  left_inv q := by
    classical
    ext k
    dsimp only
    rw [map_sum]
    rw [Finset.sum_eq_single k]
    · refine Submodule.Quotient.induction_on _ (q k) fun w ↦ ?_
      rw [natarajanComponentToQuot_mk, natarajanQuotToComponent_mk, Submodule.Quotient.eq]
      change ((crtBezoutCoeff p k * (crtMultiplier p k : ℤ) : ℤ) : ℝ) • w.1 - w.1 ∈
        natarajanCommonSublattice p Λ
      obtain ⟨t, ht⟩ := intCast_dvd_crtBezoutCoeff_mul_crtMultiplier_sub_one hp k
      rw [natarajanCommonSublattice_eq_smul_natarajanSublattice p Λ k,
        Submodule.mem_smul_pointwise_iff_exists]
      refine ⟨t • w.1, (natarajanSublattice p Λ k).smul_mem t w.2, ?_⟩
      have hsub : ((crtBezoutCoeff p k * (crtMultiplier p k : ℤ) : ℤ) : ℝ) • w.1 - w.1 =
          (((crtBezoutCoeff p k * (crtMultiplier p k : ℤ) - 1 : ℤ) : ℝ)) • w.1 := by
        rw [Int.cast_sub, Int.cast_one, sub_smul, one_smul]
      rw [hsub, ht, Int.cast_mul, Int.cast_natCast, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]
    · intro j _ hjk
      refine Submodule.Quotient.induction_on _ (q j) fun w ↦ ?_
      rw [natarajanComponentToQuot_mk, natarajanQuotToComponent_mk, Submodule.Quotient.mk_eq_zero]
      change ((crtBezoutCoeff p k * (crtMultiplier p k : ℤ) : ℤ) : ℝ) • w.1 ∈
        natarajanCommonSublattice p Λ
      have hw : w.1 ∈ (crtMultiplier p j : ℝ) • Λ := by
        simpa [natarajanSublattice_def] using w.2
      rw [Submodule.mem_smul_pointwise_iff_exists] at hw
      obtain ⟨y, hy, hwy⟩ := hw
      obtain ⟨d, hd⟩ := dvd_crtMultiplier_of_ne p hjk.symm
      rw [natarajanCommonSublattice_def, Submodule.mem_smul_pointwise_iff_exists]
      refine ⟨(crtBezoutCoeff p k * (d : ℤ)) • y, Λ.smul_mem _ hy, ?_⟩
      rw [← hwy, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, smul_smul, ← mul_crtMultiplier p k, hd]
      push_cast; ring_nf
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  right_inv q := by
    refine Submodule.Quotient.induction_on _ q fun x ↦ ?_
    simp_rw [natarajanQuotToComponent_mk, natarajanComponentToQuot_mk]
    have hsum : (∑ j : Fin r,
        (Submodule.Quotient.mk
          ⟨((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) : ℤ) : ℝ) • x.1,
            natarajanSublattice_le p Λ j (crtBezout_smul_mem_natarajanSublattice p Λ j x.2)⟩ :
          Λ ⧸ (natarajanCommonSublattice p Λ).submoduleOf Λ)) =
        Submodule.Quotient.mk
          ⟨∑ j : Fin r, ((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) : ℤ) : ℝ) • x.1,
            Λ.sum_mem fun j _ ↦
              natarajanSublattice_le p Λ j (crtBezout_smul_mem_natarajanSublattice p Λ j x.2)⟩ := by
      simp_rw [← Submodule.mkQ_apply]
      rw [← map_sum, Submodule.mkQ_apply]
      congr 1; ext; simp
    rw [hsum, Submodule.Quotient.eq]
    change (∑ j : Fin r, ((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) : ℤ) : ℝ) • x.1) - x.1 ∈
      natarajanCommonSublattice p Λ
    obtain ⟨t, ht⟩ := prodMod_dvd_sum_crtBezoutCoeff_mul_crtMultiplier_sub_one hp
    rw [natarajanCommonSublattice_def, Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨t • x.1, Λ.smul_mem t x.2, ?_⟩
    have hsub : (∑ j : Fin r, ((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) : ℤ) : ℝ) • x.1) -
        x.1 = ((((∑ j : Fin r, crtBezoutCoeff p j * (crtMultiplier p j : ℤ)) - 1 : ℤ) : ℝ)) •
        x.1 := by
      rw [← Finset.sum_smul, Int.cast_sub, Int.cast_sum, Int.cast_one, sub_smul, one_smul]
    rw [hsub, ht, Int.cast_mul, Int.cast_natCast, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]
  map_add' q₁ q₂ := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]

/-- Action of `natarajanQuotientEquiv` on quotient classes sends $(w_j \bmod \Lambda')_j$ to
$(\sum_j w_j) \bmod \Lambda'$. -/
@[simp] theorem natarajanQuotientEquiv_mk {r n : ℕ} {p : Fin r → ℕ}
    (hp : Pairwise (Nat.Coprime on p)) (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (w : ∀ j : Fin r, natarajanSublattice p Λ j) :
    natarajanQuotientEquiv hp Λ (fun j ↦ Submodule.Quotient.mk (w j)) =
      Submodule.Quotient.mk ⟨∑ j : Fin r, (w j : EuclideanSpace ℝ (Fin n)),
        Λ.sum_mem fun j _ ↦ natarajanSublattice_le p Λ j (w j).2⟩ := by
  change (∑ j : Fin r, natarajanComponentToQuot p Λ j (Submodule.Quotient.mk (w j))) = _
  simp_rw [natarajanComponentToQuot_mk, ← Submodule.mkQ_apply]
  rw [← map_sum, Submodule.mkQ_apply]
  congr 1; ext; simp

end NatarajanIsomorphism

/-! ### Section III: Natarajan decoding sublattice and uniform side-information gain -/
section NatarajanSideInfoGain

/-- Decoding sublattice $\Lambda_{S^c} = \left(\prod_{j \in S} p_j\right)\Lambda$ in the Natarajan
CRT lattice index coding scheme when the receiver has side information $S$. -/
noncomputable def natarajanSubcodeLattice {r n : ℕ} (p : Fin r → ℕ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (S : Finset (Fin r)) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) := (subProdMod p S : ℝ) • Λ

/-- Definitional unfolding of `natarajanSubcodeLattice`. -/
theorem natarajanSubcodeLattice_def {r n : ℕ} (p : Fin r → ℕ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (S : Finset (Fin r)) :
    natarajanSubcodeLattice p Λ S = (subProdMod p S : ℝ) • Λ := by rfl

/-- For pairwise coprime moduli $p_j$ and a nonempty index subset $T$, the cofactors
$\prod_{k \in T \setminus \{j\}} p_k$ ($j \in T$) generate $1$ over $\mathbb{Z}$. -/
private theorem exists_sum_mul_prod_erase_eq_one {r : ℕ} {p : Fin r → ℕ}
    (hp : Pairwise (Nat.Coprime on p)) {T : Finset (Fin r)} (hT : T.Nonempty) :
    ∃ c : Fin r → ℤ, ∑ j ∈ T, c j * ((∏ k ∈ T.erase j, p k : ℕ) : ℤ) = 1 := by
  classical
  induction hT using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine ⟨fun _ ↦ 1, ?_⟩
    simp
  | cons a U haU hU ih =>
    obtain ⟨cU, hcU⟩ := ih
    have hcop : Nat.Coprime (p a) (∏ k ∈ U, p k) :=
      Nat.Coprime.prod_right fun k hk ↦ hp fun hak ↦ haU (hak ▸ hk)
    have hgcd : Int.gcd (p a : ℤ) ((∏ k ∈ U, p k : ℕ) : ℤ) = 1 := hcop.gcd_eq_one
    have hbez := Int.gcd_eq_gcd_ab (p a : ℤ) ((∏ k ∈ U, p k : ℕ) : ℤ)
    rw [hgcd, Nat.cast_one] at hbez
    let u : ℤ := Int.gcdA (p a : ℤ) ((∏ k ∈ U, p k : ℕ) : ℤ)
    let v : ℤ := Int.gcdB (p a : ℤ) ((∏ k ∈ U, p k : ℕ) : ℤ)
    refine ⟨fun j ↦ if j = a then v else u * cU j, ?_⟩
    rw [Finset.sum_cons]
    have ha_erase : (Finset.cons a U haU).erase a = U := by
      ext x; simp only [Finset.mem_erase, Finset.mem_cons]
      exact ⟨fun ⟨hxa, h⟩ ↦ h.resolve_left hxa, fun hxU ↦ ⟨fun h ↦ haU (h ▸ hxU), Or.inr hxU⟩⟩
    have hterm_a : (if a = a then v else u * cU a) *
        ((∏ k ∈ (Finset.cons a U haU).erase a, p k : ℕ) : ℤ) =
        ((∏ k ∈ U, p k : ℕ) : ℤ) * v := by
      simp only [↓reduceIte, ha_erase, mul_comm]
    have hsum_U : ∑ j ∈ U, (if j = a then v else u * cU j) *
        ((∏ k ∈ (Finset.cons a U haU).erase j, p k : ℕ) : ℤ) =
        (p a : ℤ) * u := by
      have hterm : ∀ j ∈ U, (if j = a then v else u * cU j) *
          ((∏ k ∈ (Finset.cons a U haU).erase j, p k : ℕ) : ℤ) =
          ((p a : ℤ) * u) * (cU j * ((∏ k ∈ U.erase j, p k : ℕ) : ℤ)) := by
        intro j hj
        have hja : j ≠ a := fun h ↦ haU (h ▸ hj)
        have herase : (Finset.cons a U haU).erase j =
            Finset.cons a (U.erase j) (fun h ↦ haU (Finset.mem_of_mem_erase h)) := by
          ext x; simp only [Finset.mem_erase, Finset.mem_cons]
          constructor
          · rintro ⟨hxj, rfl | hxU⟩; · exact Or.inl rfl
            · exact Or.inr ⟨hxj, hxU⟩
          · rintro (rfl | ⟨hxj, hxU⟩); · exact ⟨hja.symm, Or.inl rfl⟩
            · exact ⟨hxj, Or.inr hxU⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ (hja h).elim), herase, Finset.prod_cons, Nat.cast_mul]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hcU, mul_one]
    rw [hterm_a, hsum_U, add_comm]
    exact hbez.symm

/-- For $j \in S^c$, the $j$-th CRT cofactor decomposes as
$m_j = \left(\prod_{k \in S} p_k\right) \cdot \left(\prod_{k \in S^c \setminus \{j\}} p_k\right)$.
-/
private theorem crtMultiplier_eq_subProdMod_mul_compl_erase {r : ℕ} (p : Fin r → ℕ)
    {S : Finset (Fin r)} {j : Fin r} (hj : j ∈ Sᶜ) :
    crtMultiplier p j = subProdMod p S * ∏ k ∈ Sᶜ.erase j, p k := by
  classical
  rw [crtMultiplier_def, subProdMod_def, ← Finset.prod_union]
  · congr 1; ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_compl]
    constructor
    · intro hkj
      by_cases hk : k ∈ S
      · exact Or.inl hk
      · exact Or.inr ⟨hkj, hk⟩
    · rintro (hk | ⟨hkj, _⟩)
      · exact fun h ↦ (Finset.mem_compl.mp hj) (h ▸ hk)
      · exact hkj
  · rw [Finset.disjoint_left]; intro k hkS hkc
    exact (Finset.mem_compl.mp (Finset.mem_of_mem_erase hkc)) hkS

/-- For pairwise coprime moduli $p_1, \dots, p_r$ and nonempty $S^c$, the sum of the Natarajan
sublattices $\sum_{j \in S^c} \Lambda_j$ equals $\left(\prod_{j \in S} p_j\right)\Lambda$. -/
theorem iSup_natarajanSublattice_compl_eq_natarajanSubcodeLattice {r n : ℕ} {p : Fin r → ℕ}
    (hp : Pairwise (Nat.Coprime on p)) (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    {S : Finset (Fin r)} (hSc : Sᶜ.Nonempty) :
    (⨆ j ∈ Sᶜ, natarajanSublattice p Λ j) = natarajanSubcodeLattice p Λ S := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun j hj x hx ↦ ?_
    rw [natarajanSublattice_def, Submodule.mem_smul_pointwise_iff_exists] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [natarajanSubcodeLattice_def, Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨((∏ k ∈ Sᶜ.erase j, p k : ℕ) : ℤ) • y, Λ.smul_mem _ hy, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, crtMultiplier_eq_subProdMod_mul_compl_erase p hj]
    push_cast; rfl
  · obtain ⟨c, hc⟩ := exists_sum_mul_prod_erase_eq_one hp hSc
    intro x hx
    rw [natarajanSubcodeLattice_def, Submodule.mem_smul_pointwise_iff_exists] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hdecomp : (subProdMod p S : ℝ) • y =
        ∑ j ∈ Sᶜ, (crtMultiplier p j : ℝ) • (c j • y) := by
      have hterm : ∀ j ∈ Sᶜ, (crtMultiplier p j : ℝ) • (c j • y) =
          (((c j * ((∏ k ∈ Sᶜ.erase j, p k : ℕ) : ℤ) : ℤ) : ℝ) * (subProdMod p S : ℝ)) • y := by
        intro j hj
        rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul,
          crtMultiplier_eq_subProdMod_mul_compl_erase p hj]
        push_cast; congr 1; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, ← Finset.sum_mul]
      have hsum_one : (∑ j ∈ Sᶜ, ((c j * ((∏ k ∈ Sᶜ.erase j, p k : ℕ) : ℤ) : ℤ) : ℝ)) = 1 := by
        exact_mod_cast hc
      rw [hsum_one, one_mul]
    rw [hdecomp]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    refine Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ?_)
    rw [natarajanSublattice_def, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨c j • y, Λ.smul_mem (c j) hy, rfl⟩

/-- Unconditional sublattice-sum identity including the common sublattice $\Lambda' = q\Lambda$:
$\left(\sum_{j \in S^c} \Lambda_j\right) + \Lambda' = \left(\prod_{j \in S} p_j\right)\Lambda$
for every subset $S \subseteq \{1, \dots, r\}$. -/
theorem iSup_natarajanSublattice_compl_sup_common_eq_natarajanSubcodeLattice {r n : ℕ}
    {p : Fin r → ℕ} (hp : Pairwise (Nat.Coprime on p))
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (S : Finset (Fin r)) :
    (⨆ j ∈ Sᶜ, natarajanSublattice p Λ j) ⊔ natarajanCommonSublattice p Λ =
      natarajanSubcodeLattice p Λ S := by
  by_cases hSc : Sᶜ.Nonempty
  · rw [iSup_natarajanSublattice_compl_eq_natarajanSubcodeLattice hp Λ hSc, sup_eq_left]
    intro x hx
    rw [natarajanCommonSublattice_def, Submodule.mem_smul_pointwise_iff_exists] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [natarajanSubcodeLattice_def, Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨(subProdMod p Sᶜ : ℤ) • y, Λ.smul_mem _ hy, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, ← subProdMod_mul_compl p S]
    push_cast; rfl
  · have hSc_empty : Sᶜ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSc
    have hS_univ : S = Finset.univ := by
      rw [← compl_compl S, hSc_empty, Finset.compl_empty]
    simp [hS_univ, natarajanCommonSublattice_def, natarajanSubcodeLattice_def]

/-- Minimum Euclidean distance of the Natarajan decoding sublattice:
$d_{\min}(\Lambda_{S^c}) = \left(\prod_{j \in S} p_j\right) d_{\min}(\Lambda)$. -/
theorem minNorm_natarajanSubcodeLattice {r n : ℕ} (p : Fin r → ℕ) [∀ j : Fin r, NeZero (p j)]
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (S : Finset (Fin r)) (hn : 0 < n) :
    ZLattice.minNorm (natarajanSubcodeLattice p Λ S) =
      (subProdMod p S : ℝ) * ZLattice.minNorm Λ := by
  have := nontrivial_euclideanSpace_of_pos'' hn
  have hc_pos : (0 : ℝ) < (subProdMod p S : ℝ) := Nat.cast_pos.mpr (subProdMod_pos p S)
  have : NeZero (subProdMod p S : ℝ) := ⟨hc_pos.ne'⟩
  have hsim : (((subProdMod p S : ℝ) • Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) =
      (subProdMod p S : ℝ) • ((LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) ''
        (Λ : Set (EuclideanSpace ℝ (Fin n)))) := by simp
  rw [natarajanSubcodeLattice_def]
  exact ZLattice.minNorm_eq_mul_of_similarity
    (L₁ := (subProdMod p S : ℝ) • Λ) (L₂ := Λ) hc_pos hsim

/-- Side-information rate of the Natarajan scheme with message alphabet sizes $p_j^n$:
$R_S = \log_2\left(\prod_{j \in S} p_j\right)$. -/
theorem sideInfoRate_natarajan {r n : ℕ} (p : Fin r → ℕ) [∀ j : Fin r, NeZero (p j)]
    (S : Finset (Fin r)) (hn : 0 < n) :
    sideInfoRate n (fun j ↦ (p j) ^ n) S = Real.logb 2 (subProdMod p S : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [sideInfoRate_def, subProdMod_def, Nat.cast_prod,
    Real.logb_prod _ _ fun j _ ↦ Nat.cast_ne_zero.mpr (NeZero.ne (p j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [messageRate_prime_pow hn, div_self hn_ne, Real.rpow_one]

/-- Exact side-information gain of the Natarajan CRT lattice index code for any nonempty
side-information set $S$: $\Gamma(\Lambda, S) = 20 \log_{10} 2\ \mathrm{dB/bit/dim}$. -/
theorem sideInfoGain_natarajan {r n : ℕ} {p : Fin r → ℕ}
    (hp : ∀ j : Fin r, Nat.Prime (p j))
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {S : Finset (Fin r)} (hS : S.Nonempty) (hn : 0 < n) :
    sideInfoGain (ZLattice.minNorm Λ) (ZLattice.minNorm (natarajanSubcodeLattice p Λ S))
        (sideInfoRate n (fun j ↦ (p j) ^ n) S) =
      20 * Real.logb 10 2 := by
  have := nontrivial_euclideanSpace_of_pos'' hn
  have : ∀ j : Fin r, NeZero (p j) := neZero_of_prime hp
  have hd0_ne : ZLattice.minNorm Λ ≠ 0 := (ZLattice.minNorm_pos Λ).ne'
  have hpS_gt : (1 : ℝ) < (subProdMod p S : ℝ) := by
    exact_mod_cast one_lt_subProdMod_of_prime hp hS
  have hlog2_ne : Real.logb 2 (subProdMod p S : ℝ) ≠ 0 :=
    (Real.logb_pos one_lt_two hpS_gt).ne'
  have hlog2_real_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [sideInfoGain_eq, minNorm_natarajanSubcodeLattice p Λ S hn, sideInfoRate_natarajan p S hn,
    mul_div_cancel_right₀ _ hd0_ne]
  have hbase : Real.logb 10 (subProdMod p S : ℝ) =
      Real.logb 10 2 * Real.logb 2 (subProdMod p S : ℝ) := by
    simp only [Real.logb]; field_simp
  rw [hbase, ← mul_assoc, mul_div_cancel_right₀ _ hlog2_ne]

/-- The Natarajan CRT lattice index code achieves uniform side-information gain
$20 \log_{10} 2\ \mathrm{dB/bit/dim}$ over all proper nonempty side-information sets $S$. -/
theorem hasUniformSideInfoGain_natarajan {r n : ℕ} {p : Fin r → ℕ}
    (hp : ∀ j : Fin r, Nat.Prime (p j))
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hn : 0 < n) :
    HasUniformSideInfoGain
      (fun S ↦ sideInfoGain (ZLattice.minNorm Λ) (ZLattice.minNorm (natarajanSubcodeLattice p Λ S))
        (sideInfoRate n (fun j ↦ (p j) ^ n) S))
      {S : Finset (Fin r) | S.Nonempty ∧ Sᶜ.Nonempty}
      (20 * Real.logb 10 2) := by
  rw [hasUniformSideInfoGain_iff]
  exact fun _ hS ↦ sideInfoGain_natarajan hp Λ hS.1 hn

/-- When $r \ge 2$, the overall side-information gain of the Natarajan CRT lattice index code
equals $20 \log_{10} 2\ \mathrm{dB/bit/dim}$. -/
theorem overallSideInfoGain_natarajan {r n : ℕ} {p : Fin r → ℕ}
    (hp : ∀ j : Fin r, Nat.Prime (p j))
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hn : 0 < n) (hr : 2 ≤ r) :
    overallSideInfoGain
      (fun S ↦ sideInfoGain (ZLattice.minNorm Λ) (ZLattice.minNorm (natarajanSubcodeLattice p Λ S))
        (sideInfoRate n (fun j ↦ (p j) ^ n) S))
      {S : Finset (Fin r) | S.Nonempty ∧ Sᶜ.Nonempty} =
      20 * Real.logb 10 2 := by
  have hne : ({S : Finset (Fin r) | S.Nonempty ∧ Sᶜ.Nonempty}).Nonempty := by
    refine ⟨{⟨0, by omega⟩}, Finset.singleton_nonempty _, ⟨⟨1, by omega⟩, ?_⟩⟩
    simp [Fin.ext_iff]
  exact overallSideInfoGain_eq_of_hasUniformSideInfoGain hne
    (hasUniformSideInfoGain_natarajan hp Λ hn)

/-- Concrete non-degenerate joint-hypothesis witness instantiating
`hasUniformSideInfoGain_natarajan` and `overallSideInfoGain_natarajan` for $r = 2$, $n = 2$,
$p = (2, 5)$, and $\Lambda = 3 \mathbb{Z}^2$. -/
theorem nonvacuity_natarajan_index_code :
    let p : Fin 2 → ℕ := ![2, 5]
    let Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
      (3 : ℝ) • stdEuclideanLattice 2
    let receivers : Set (Finset (Fin 2)) := {S : Finset (Fin 2) | S.Nonempty ∧ Sᶜ.Nonempty}
    (∀ j : Fin 2, Nat.Prime (p j)) ∧ Function.Injective p ∧
      DiscreteTopology Λ ∧ IsZLattice ℝ Λ ∧
      HasUniformSideInfoGain
        (fun S ↦ sideInfoGain (ZLattice.minNorm Λ)
          (ZLattice.minNorm (natarajanSubcodeLattice p Λ S))
          (sideInfoRate 2 (fun j ↦ (p j) ^ 2) S))
        receivers (20 * Real.logb 10 2) ∧
      overallSideInfoGain
        (fun S ↦ sideInfoGain (ZLattice.minNorm Λ)
          (ZLattice.minNorm (natarajanSubcodeLattice p Λ S))
          (sideInfoRate 2 (fun j ↦ (p j) ^ 2) S))
        receivers = 20 * Real.logb 10 2 := by
  dsimp only
  let p : Fin 2 → ℕ := ![2, 5]
  let Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
    (3 : ℝ) • stdEuclideanLattice 2
  have hp : ∀ j : Fin 2, Nat.Prime (p j) := fun j ↦ by fin_cases j <;> decide
  have hinj : Function.Injective p := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [p]
  have : NeZero (3 : ℝ) := ⟨by norm_num⟩
  have hdisc : DiscreteTopology Λ := inferInstance
  have hlat : IsZLattice ℝ Λ := inferInstance
  exact ⟨hp, hinj, hdisc, hlat,
    hasUniformSideInfoGain_natarajan (n := 2) hp Λ (by norm_num),
    overallSideInfoGain_natarajan (n := 2) hp Λ (by norm_num) (le_refl 2)⟩

end NatarajanSideInfoGain

/-! ### Section IV.A: Remark 1 equivalence ($k = n$, $\Lambda = \mathbb{Z}^n$) -/
section Remark1Equivalence

/-- Componentwise additive isomorphism
$\Lambda_A(\top) / p_j\mathbb{Z}^n \simeq_+ \Lambda_j^{\mathrm{Nat}} / q\mathbb{Z}^n$
given by scaling by the Bézout-CRT idempotent $x_j m_j$, with inverse given by inclusion
$m_j\mathbb{Z}^n / q\mathbb{Z}^n \to \mathbb{Z}^n / p_j\mathbb{Z}^n$. -/
noncomputable def topQuotientToNatarajanEquiv {r n : ℕ} {p : Fin r → ℕ}
    (hp : Pairwise (Nat.Coprime on p)) (j : Fin r) :
    (constructionALattice (⊤ : Submodule (ZMod (p j)) (Fin n → ZMod (p j))) ⧸
      ((p j : ℝ) • stdEuclideanLattice n).submoduleOf
        (constructionALattice (⊤ : Submodule (ZMod (p j)) (Fin n → ZMod (p j))))) ≃+
    (natarajanSublattice p (stdEuclideanLattice n) j ⧸
      (natarajanCommonSublattice p (stdEuclideanLattice n)).submoduleOf
        (natarajanSublattice p (stdEuclideanLattice n) j)) := by
  let Ltop := constructionALattice (⊤ : Submodule (ZMod (p j)) (Fin n → ZMod (p j)))
  let Lnat := natarajanSublattice p (stdEuclideanLattice n) j
  let Qtop := ((p j : ℝ) • stdEuclideanLattice n).submoduleOf Ltop
  let Qnat := (natarajanCommonSublattice p (stdEuclideanLattice n)).submoduleOf Lnat
  have htop_eq : Ltop = stdEuclideanLattice n := constructionALattice_top
  let toLin : Ltop →ₗ[ℤ] Lnat :=
    { toFun := fun x ↦ ⟨((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) : ℤ) : ℝ) • x.1,
        crtBezout_smul_mem_natarajanSublattice p (stdEuclideanLattice n) j
          (htop_eq ▸ x.2)⟩
      map_add' := fun x y ↦ Subtype.ext (smul_add _ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (by
        change ((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) : ℤ) : ℝ) • (c • x.1) =
          c • (((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) : ℤ) : ℝ) • x.1)
        rw [smul_comm]) }
  let invLin : Lnat →ₗ[ℤ] Ltop :=
    Submodule.inclusion (by rw [htop_eq]; exact natarajanSublattice_le p _ j)
  let f : (Ltop ⧸ Qtop) →ₗ[ℤ] (Lnat ⧸ Qnat) :=
    Submodule.liftQ Qtop (Qnat.mkQ.comp toLin) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      change ((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) : ℤ) : ℝ) • x.1 ∈
        natarajanCommonSublattice p (stdEuclideanLattice n)
      have hx' : x.1 ∈ (p j : ℝ) • stdEuclideanLattice n := hx
      rw [Submodule.mem_smul_pointwise_iff_exists] at hx'
      obtain ⟨y, hy, hxy⟩ := hx'
      rw [natarajanCommonSublattice_def, Submodule.mem_smul_pointwise_iff_exists]
      refine ⟨crtBezoutCoeff p j • y, (stdEuclideanLattice n).smul_mem _ hy, ?_⟩
      rw [← hxy, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, smul_smul, ← mul_crtMultiplier p j]
      push_cast; ring_nf
  let g : (Lnat ⧸ Qnat) →ₗ[ℤ] (Ltop ⧸ Qtop) :=
    Submodule.liftQ Qnat (Qtop.mkQ.comp invLin) fun u hu ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      change u.1 ∈ (p j : ℝ) • stdEuclideanLattice n
      have hu' : u.1 ∈ natarajanCommonSublattice p (stdEuclideanLattice n) := hu
      rw [natarajanCommonSublattice_eq_smul_natarajanSublattice p _ j,
        Submodule.mem_smul_pointwise_iff_exists] at hu'
      obtain ⟨y, hy, huy⟩ := hu'
      rw [Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨y, natarajanSublattice_le p _ j hy, huy⟩
  refine
    { toFun := f
      invFun := g
      left_inv := fun q ↦ Submodule.Quotient.induction_on _ q fun x ↦ by
        change Submodule.Quotient.mk ⟨((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) : ℤ) : ℝ) •
          x.1, _⟩ = Submodule.Quotient.mk x
        rw [Submodule.Quotient.eq]
        change ((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) : ℤ) : ℝ) • x.1 - x.1 ∈
          (p j : ℝ) • stdEuclideanLattice n
        obtain ⟨t, ht⟩ := intCast_dvd_crtBezoutCoeff_mul_crtMultiplier_sub_one hp j
        rw [Submodule.mem_smul_pointwise_iff_exists]
        refine ⟨t • x.1, (stdEuclideanLattice n).smul_mem t (htop_eq ▸ x.2), ?_⟩
        have hsub : ((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) : ℤ) : ℝ) • x.1 - x.1 =
            (((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) - 1 : ℤ) : ℝ)) • x.1 := by
          rw [Int.cast_sub, Int.cast_one, sub_smul, one_smul]
        rw [hsub, ht, Int.cast_mul, Int.cast_natCast, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]
      right_inv := fun q ↦ Submodule.Quotient.induction_on _ q fun u ↦ by
        change Submodule.Quotient.mk ⟨((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) : ℤ) : ℝ) •
          u.1, _⟩ = Submodule.Quotient.mk u
        rw [Submodule.Quotient.eq]
        change ((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) : ℤ) : ℝ) • u.1 - u.1 ∈
          natarajanCommonSublattice p (stdEuclideanLattice n)
        obtain ⟨t, ht⟩ := intCast_dvd_crtBezoutCoeff_mul_crtMultiplier_sub_one hp j
        rw [natarajanCommonSublattice_eq_smul_natarajanSublattice p _ j,
          Submodule.mem_smul_pointwise_iff_exists]
        refine ⟨t • u.1, Lnat.smul_mem t u.2, ?_⟩
        have hsub : ((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) : ℤ) : ℝ) • u.1 - u.1 =
            (((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) - 1 : ℤ) : ℝ)) • u.1 := by
          rw [Int.cast_sub, Int.cast_one, sub_smul, one_smul]
        rw [hsub, ht, Int.cast_mul, Int.cast_natCast, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]
      map_add' := map_add f }

/-- Action of `topQuotientToNatarajanEquiv` on a quotient class `mk x`. -/
@[simp] theorem topQuotientToNatarajanEquiv_mk {r n : ℕ} {p : Fin r → ℕ}
    (hp : Pairwise (Nat.Coprime on p)) (j : Fin r)
    (x : constructionALattice (⊤ : Submodule (ZMod (p j)) (Fin n → ZMod (p j)))) :
    topQuotientToNatarajanEquiv hp j (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        ⟨((crtBezoutCoeff p j * (crtMultiplier p j : ℤ) : ℤ) : ℝ) • x.1,
          crtBezout_smul_mem_natarajanSublattice p (stdEuclideanLattice n) j
            (constructionALattice_top ▸ x.2)⟩ := by rfl

/-- Canonical quotient identification between $\Lambda_{\pi_A}(\top, \dots, \top) / q\mathbb{Z}^n$
and $\mathbb{Z}^n / q\mathbb{Z}^n$ induced by `constructionPiALattice_top`. -/
noncomputable def topPiAQuotientEquiv {r n : ℕ} (p : Fin r → ℕ) :
    (constructionPiALattice p (fun _ ↦ (⊤ : Submodule (ZMod _) (Fin n → ZMod _))) ⧸
      ((prodMod p : ℝ) • stdEuclideanLattice n).submoduleOf
        (constructionPiALattice p (fun _ ↦ (⊤ : Submodule (ZMod _) (Fin n → ZMod _))))) ≃+
    (stdEuclideanLattice n ⧸
      (natarajanCommonSublattice p (stdEuclideanLattice n)).submoduleOf
        (stdEuclideanLattice n)) := by
  let Lpi := constructionPiALattice p (fun _ ↦ (⊤ : Submodule (ZMod _) (Fin n → ZMod _)))
  let Lstd := stdEuclideanLattice n
  let Qpi := ((prodMod p : ℝ) • Lstd).submoduleOf Lpi
  let Qnat := (natarajanCommonSublattice p Lstd).submoduleOf Lstd
  have hpi : Lpi = Lstd := constructionPiALattice_top p
  let f : (Lpi ⧸ Qpi) →ₗ[ℤ] (Lstd ⧸ Qnat) :=
    Submodule.liftQ Qpi (Qnat.mkQ.comp (Submodule.inclusion hpi.le)) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      change x.1 ∈ natarajanCommonSublattice p Lstd
      rw [natarajanCommonSublattice_def]
      exact hx
  let g : (Lstd ⧸ Qnat) →ₗ[ℤ] (Lpi ⧸ Qpi) :=
    Submodule.liftQ Qnat (Qpi.mkQ.comp (Submodule.inclusion hpi.ge)) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      have hx' : x.1 ∈ natarajanCommonSublattice p Lstd := hx
      rw [natarajanCommonSublattice_def] at hx'
      exact hx'
  exact
    { toFun := f
      invFun := g
      left_inv := fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl
      right_inv := fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl
      map_add' := map_add f }

/-- Action of `topPiAQuotientEquiv` on a quotient class `mk x`. -/
@[simp] theorem topPiAQuotientEquiv_mk {r n : ℕ} (p : Fin r → ℕ)
    (x : constructionPiALattice p (fun _ ↦ (⊤ : Submodule (ZMod _) (Fin n → ZMod _)))) :
    topPiAQuotientEquiv p (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨x.1, (constructionPiALattice_top p).le x.2⟩ := by rfl

/-- Remark 1 commutative triangle: at $k = n$ ($\mathcal{C}_j = \top$) and $\Lambda = \mathbb{Z}^n$,
the CRT lattice index code isomorphism `crtQuotientEquiv` corresponds directly to the Natarajan
CRT quotient isomorphism `natarajanQuotientEquiv` via `topQuotientToNatarajanEquiv` and
`topPiAQuotientEquiv`. -/
theorem remark1_crtQuotientEquiv_eq_natarajanQuotientEquiv {r n : ℕ} {p : Fin r → ℕ}
    [∀ j : Fin r, NeZero (p j)] (hp : Pairwise (Nat.Coprime on p))
    (q : ∀ j : Fin r,
      constructionALattice (⊤ : Submodule (ZMod (p j)) (Fin n → ZMod (p j))) ⧸
        ((p j : ℝ) • stdEuclideanLattice n).submoduleOf
          (constructionALattice (⊤ : Submodule (ZMod (p j)) (Fin n → ZMod (p j))))) :
    topPiAQuotientEquiv p (crtQuotientEquiv hp (fun _ ↦ ⊤) q) =
      natarajanQuotientEquiv hp (stdEuclideanLattice n)
        (fun j ↦ topQuotientToNatarajanEquiv hp j (q j)) := by
  have hrep : ∀ j : Fin r, ∃ z : Fin n → ℤ,
      ∃ hz : intToEuclidean z ∈
        constructionALattice (⊤ : Submodule (ZMod (p j)) (Fin n → ZMod (p j))),
        Submodule.Quotient.mk ⟨intToEuclidean z, hz⟩ = q j := by
    intro j
    refine Submodule.Quotient.induction_on _ (q j) fun x ↦ ?_
    obtain ⟨z, _, hzx⟩ := mem_constructionALattice_iff.mp x.2
    refine ⟨z, hzx.symm ▸ x.2, ?_⟩
    congr 1; exact Subtype.ext hzx
  choose z hz hq using hrep
  have hq_eq : q = fun j ↦ Submodule.Quotient.mk ⟨intToEuclidean (z j), hz j⟩ :=
    funext fun j ↦ (hq j).symm
  rw [hq_eq, crtQuotientEquiv_mk hp (fun _ ↦ ⊤) z hz, topPiAQuotientEquiv_mk]
  simp_rw [topQuotientToNatarajanEquiv_mk]
  rw [natarajanQuotientEquiv_mk hp (stdEuclideanLattice n)]
  congr 1; ext i
  simp [intToEuclidean_apply, Finset.sum_apply]

/-- Remark 1 side-information gain identification: for distinct primes $p_1, \dots, p_r$,
$n > 0$, and full component codes $\mathcal{C}_j = \top \le \mathbb{Z}_{p_j}^n$ ($k_j = n$),
the CRT scheme recovers the exact uniform Natarajan side-information gain $20 \log_{10} 2$ on every
nonempty subset $S$ and overall gain $20 \log_{10} 2$ when $r \ge 2$. -/
theorem remark1_crtSideInfoGain_top {r n : ℕ} {p : Fin r → ℕ}
    (hp : ∀ j : Fin r, Nat.Prime (p j)) (hinj : Function.Injective p) (hn : 0 < n) :
    let C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j)) := fun _ ↦ ⊤
    (∀ S : Finset (Fin r), S.Nonempty → crtSideInfoGain p C S = 20 * Real.logb 10 2) ∧
      (2 ≤ r → crtOverallSideInfoGain p C {S : Finset (Fin r) | S.Nonempty ∧ Sᶜ.Nonempty} =
        20 * Real.logb 10 2) := by
  dsimp only
  let C : ∀ j : Fin r, Submodule (ZMod (p j)) (Fin n → ZMod (p j)) := fun _ ↦ ⊤
  have hcop : Pairwise (Nat.Coprime on p) := pairwise_coprime_of_prime_injective hp hinj
  have : ∀ j : Fin r, NeZero (p j) := neZero_of_prime hp
  have hcard : ∀ j : Fin r, Nat.card (C j) = (p j) ^ n := fun j ↦ by
    have : Fact (Nat.Prime (p j)) := ⟨hp j⟩
    have hfin : Module.finrank (ZMod (p j)) (C j) = n := by
      simp [C]
    rw [card_component_code_eq_pow_finrank (hp j) (C j), hfin]
  have hgain : ∀ S : Finset (Fin r), S.Nonempty → crtSideInfoGain p C S = 20 * Real.logb 10 2 := by
    intro S hS
    rw [crtSideInfoGain_def, crtMinDist_def, crtSubcodeMinDist_def, crtSideInfoRate_def]
    have hpi : constructionPiALattice p C = stdEuclideanLattice n :=
      constructionPiALattice_top p
    have hsub : crtSubcodeLattice p C S =
        natarajanSubcodeLattice p (stdEuclideanLattice n) S := by
      rw [crtSubcodeLattice_top_eq_smul_stdEuclideanLattice hcop S, natarajanSubcodeLattice_def]
    have hrate : sideInfoRate n (fun j ↦ Nat.card (C j)) S =
        sideInfoRate n (fun j ↦ (p j) ^ n) S := by
      simp only [sideInfoRate_def, hcard]
    rw [hpi, hsub, hrate]
    exact sideInfoGain_natarajan hp (stdEuclideanLattice n) hS hn
  refine ⟨hgain, fun hr ↦ ?_⟩
  have hne : ({S : Finset (Fin r) | S.Nonempty ∧ Sᶜ.Nonempty}).Nonempty := by
    refine ⟨{⟨0, by omega⟩}, Finset.singleton_nonempty _, ⟨⟨1, by omega⟩, ?_⟩⟩
    simp [Fin.ext_iff]
  rw [crtOverallSideInfoGain_def]
  exact overallSideInfoGain_eq_of_hasUniformSideInfoGain hne
    (hasUniformSideInfoGain_iff.mpr fun S hS ↦ hgain S hS.1)

end Remark1Equivalence

/-! ### Numerical bounds for $20 \log_{10} 2$ and $30 \log_{10} 2$ -/
section NumericalBounds

/-- Rational enclosure $\frac{59}{196} < \log_{10} 2 < \frac{146}{485}$ obtained from the
exact integer power inequalities $10^{59} < 2^{196}$ and $2^{485} < 10^{146}$. -/
theorem logb_ten_two_bounds :
    (59 : ℝ) / 196 < Real.logb 10 2 ∧ Real.logb 10 2 < (146 : ℝ) / 485 := by
  have hlog10_pos : (0 : ℝ) < Real.log 10 := Real.log_pos (by norm_num)
  constructor
  · have hpow : ((10 : ℝ) ^ (59 : ℕ)) < (2 : ℝ) ^ (196 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [Real.logb, div_lt_div_iff₀ (by norm_num) hlog10_pos]
    norm_num at hlog ⊢; linarith
  · have hpow : ((2 : ℝ) ^ (485 : ℕ)) < (10 : ℝ) ^ (146 : ℕ) := by
      have h2 : ((2 : ℝ) ^ (485 : ℕ)) = (2 : ℝ) ^ (240 : ℕ) * (2 : ℝ) ^ (245 : ℕ) := by
        rw [← pow_add]
      have h10 : ((10 : ℝ) ^ (146 : ℕ)) = (10 : ℝ) ^ (73 : ℕ) * (10 : ℝ) ^ (73 : ℕ) := by
        rw [← pow_add]
      rw [h2, h10]; norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [Real.logb, div_lt_div_iff₀ hlog10_pos (by norm_num)]
    norm_num at hlog ⊢; linarith

/-- Numerical approximation for the uniform side-information gain constant:
$6.02 < 20 \log_{10} 2 < 6.021$. -/
theorem twenty_logb_ten_two_bounds :
    (6.02 : ℝ) < 20 * Real.logb 10 2 ∧ 20 * Real.logb 10 2 < (6.021 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := logb_ten_two_bounds
  constructor <;> linarith

/-- Numerical approximation for the $k / n = 2 / 3$ upper bound constant:
$9.03 < 30 \log_{10} 2 < 9.031$. -/
theorem thirty_logb_ten_two_bounds :
    (9.03 : ℝ) < 30 * Real.logb 10 2 ∧ 30 * Real.logb 10 2 < (9.031 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := logb_ten_two_bounds
  constructor <;> linarith

end NumericalBounds

end Papers.arxiv_2501_14921

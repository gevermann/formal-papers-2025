module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songpon Sriwongsa, "Non-commuting graphs of
   projective spaces over central quotients of Lie algebras", arXiv:2505.00726,
   https://arxiv.org/abs/2505.00726. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Unitary
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.Weights.IsSimple
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2505_00726.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Papers.arxiv_2505_00726.Basic
import Papers.arxiv_2505_00726.ComplexCT
import Papers.arxiv_2505_00726.Isomorphism
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Sl2.Basic

/-!
# Real Semisimple CT Models and Complexification Helpers

Properties of the three real semisimple commutative transitive (CT) Lie algebra models
($\mathfrak{su}(2)$, $\mathfrak{sl}_2(\mathbb{R})$, and
$\mathfrak{sl}_2(\mathbb{C})_{\mathbb{R}}$), together with real complexification maps and
the non-simple complexification branch of Gorbatsevich (2017), Lemmas 1--2.

## Main declarations

- `Papers.arxiv_2505_00726.suFinTwoBasis`: the standard $3$-element real basis of
  $\mathfrak{su}(2)$.
- `Papers.arxiv_2505_00726.isCTLieAlgebra_su_fin_two`,
  `Papers.arxiv_2505_00726.nonCommutingGraph_su_fin_two_eq_top`,
  `Papers.arxiv_2505_00726.killingForm_su_fin_two_neg`: CT, completeness, and negative-definite
  Killing form of $\mathfrak{su}(2)$.
- `Papers.arxiv_2505_00726.nonCommutingGraph_sl_fin_two_real_eq_top`,
  `Papers.arxiv_2505_00726.exists_killingForm_nonneg_sl_fin_two_real`: completeness and
  noncompactness of $\mathfrak{sl}_2(\mathbb{R})$.
- `Papers.arxiv_2505_00726.nonCommutingGraph_restrictScalars_sl_fin_two_complex_ne_top`,
  `Papers.arxiv_2505_00726.exists_killingForm_nonneg_restrictScalars_sl_fin_two_complex`:
  non-completeness and noncompactness of $\mathfrak{sl}_2(\mathbb{C})_{\mathbb{R}}$.
- `Papers.arxiv_2505_00726.exists_lieEquiv_restrictScalars_sl_fin_two_of_not_isSimple`:
  real Lie algebra isomorphism $L \cong \mathfrak{sl}_2(\mathbb{C})_{\mathbb{R}}$ when
  $\mathbb{C} \otimes_{\mathbb{R}} L$ is not simple.

## Source correspondence

- `main.tex` (`arXiv:2505.00726`), Subsection `\ref{CT}`:
  supporting models and Case 1 of Gorbatsevich (2017), Lemmas 1--2, used in Corollary 3.10
  (lines 550--563).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_00726

section Models

private lemma nonCommutingGraph_eq_top_of_span {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (hsp : ∀ x y : L, x ≠ 0 → ⁅x, y⁆ = 0 → y ∈ Submodule.span ℝ ({x} : Set L)) :
    nonCommutingGraph ℝ L = ⊤ :=
  (nonCommutingGraph_eq_top_iff ℝ L).mpr fun x hx ↦ le_antisymm
    (fun y hy ↦ Submodule.mem_sup_left (hsp x y
      (fun h0 ↦ hx (h0 ▸ (LieAlgebra.center ℝ L).zero_mem))
      (by rw [← lie_skew, (mem_centralizerElem ℝ _).mp hy, neg_zero])))
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (self_mem_centralizerElem ℝ _ x))
      (center_le_centralizerElem ℝ _ x))

section SuTwo
private noncomputable def suFinTwoEquivFun :
    LieAlgebra.Unitary.su (Fin 2) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun A := ![2 * (A.1 0 1).im, 2 * (A.1 0 1).re, 2 * (A.1 0 0).im]
  map_add' _ _ := by ext k; fin_cases k <;> simp [Complex.add_im, Complex.add_re, mul_add]
  map_smul' _ _ := by
    ext k; fin_cases k <;>
      simp [SetLike.val_smul, Complex.real_smul, Complex.mul_im, Complex.mul_re] <;> ring
  invFun v := ⟨!![((v 2 / 2 : ℝ) : ℂ) * Complex.I,
      ((v 1 / 2 : ℝ) : ℂ) + ((v 0 / 2 : ℝ) : ℂ) * Complex.I;
      -((v 1 / 2 : ℝ) : ℂ) + ((v 0 / 2 : ℝ) : ℂ) * Complex.I,
      -(((v 2 / 2 : ℝ) : ℂ) * Complex.I)], by
    rw [LieAlgebra.Unitary.mem_su]; refine ⟨?_, by simp [Matrix.trace_fin_two]⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply] <;> ring⟩
  left_inv A := Subtype.ext <| by
    have h00 := LieAlgebra.Unitary.diag_re_eq_zero_of_mem_u (LieAlgebra.Unitary.su_le_u _ A.2) 0
    have h11 : A.1 1 1 = -A.1 0 0 := eq_neg_of_add_eq_zero_right
      (by simpa [Matrix.trace_fin_two] using LieAlgebra.Unitary.trace_eq_zero_of_mem_su A.2)
    have h10 := LieAlgebra.Unitary.mem_u_iff_entry.mp (LieAlgebra.Unitary.su_le_u (Fin 2) A.2) 1 0
    have hre := congrArg Complex.re h10; have him := congrArg Complex.im h10; simp at hre him
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [h00, h11] <;> linarith
  right_inv v := by ext k; fin_cases k <;> simp <;> ring

/-- The standard $3$-element real basis of $\mathfrak{su}(2)$, with entries
$e_0 = \frac{i}{2}(E_{01} + E_{10})$, $e_1 = \frac{1}{2}(E_{01} - E_{10})$, and
$e_2 = \frac{i}{2}(E_{00} - E_{11})$. -/
noncomputable def suFinTwoBasis : Module.Basis (Fin 3) ℝ (LieAlgebra.Unitary.su (Fin 2)) :=
  Module.Basis.ofEquivFun suFinTwoEquivFun

/-- Bracket relation $[e_2, e_0] = -e_1$ in $\mathfrak{su}(2)$. -/
theorem lie_suFinTwoBasis_two_zero :
    ⁅suFinTwoBasis 2, suFinTwoBasis 0⁆ = -suFinTwoBasis 1 := Subtype.ext <| by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [suFinTwoBasis, suFinTwoEquivFun, LieSubalgebra.coe_bracket, Ring.lie_def] <;> ring

/-- Bracket relation $[e_2, e_1] = e_0$ in $\mathfrak{su}(2)$. -/
theorem lie_suFinTwoBasis_two_one :
    ⁅suFinTwoBasis 2, suFinTwoBasis 1⁆ = suFinTwoBasis 0 := Subtype.ext <| by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [suFinTwoBasis, suFinTwoEquivFun, LieSubalgebra.coe_bracket, Ring.lie_def] <;> ring

/-- Bracket relation $[e_0, e_1] = -e_2$ in $\mathfrak{su}(2)$. -/
theorem lie_suFinTwoBasis_zero_one :
    ⁅suFinTwoBasis 0, suFinTwoBasis 1⁆ = -suFinTwoBasis 2 := Subtype.ext <| by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [suFinTwoBasis, suFinTwoEquivFun, LieSubalgebra.coe_bracket, Ring.lie_def] <;> ring

/-- The real vector space dimension of $\mathfrak{su}(2)$ is $3$. -/
theorem finrank_su_fin_two : Module.finrank ℝ (LieAlgebra.Unitary.su (Fin 2)) = 3 := by
  rw [Module.finrank_eq_card_basis suFinTwoBasis, Fintype.card_fin]

private lemma mem_span_singleton_of_lie_eq_zero_su {x y : LieAlgebra.Unitary.su (Fin 2)}
    (hx : x ≠ 0) (hxy : ⁅x, y⁆ = 0) :
    y ∈ Submodule.span ℝ ({x} : Set (LieAlgebra.Unitary.su (Fin 2))) := by
  let cx := suFinTwoBasis.repr x; let cy := suFinTwoBasis.repr y
  have hx_eq : x = cx 0 • suFinTwoBasis 0 + cx 1 • suFinTwoBasis 1 + cx 2 • suFinTwoBasis 2 :=
    (suFinTwoBasis.sum_repr x).symm.trans (Fin.sum_univ_three _)
  have hy_eq : y = cy 0 • suFinTwoBasis 0 + cy 1 • suFinTwoBasis 1 + cy 2 • suFinTwoBasis 2 :=
    (suFinTwoBasis.sum_repr y).symm.trans (Fin.sum_univ_three _)
  have hbr : ⁅x, y⁆ = (cx 2 * cy 1 - cx 1 * cy 2) • suFinTwoBasis 0 +
      (cx 0 * cy 2 - cx 2 * cy 0) • suFinTwoBasis 1 +
      (cx 1 * cy 0 - cx 0 * cy 1) • suFinTwoBasis 2 := by
    conv_lhs => rw [hx_eq, hy_eq]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_neg, smul_zero,
      lie_suFinTwoBasis_two_zero, lie_suFinTwoBasis_two_one, lie_suFinTwoBasis_zero_one,
      show ⁅suFinTwoBasis 0, suFinTwoBasis 2⁆ = suFinTwoBasis 1 from by
        rw [← lie_skew, lie_suFinTwoBasis_two_zero, neg_neg],
      show ⁅suFinTwoBasis 1, suFinTwoBasis 2⁆ = -suFinTwoBasis 0 from by
        rw [← lie_skew, lie_suFinTwoBasis_two_one],
      show ⁅suFinTwoBasis 1, suFinTwoBasis 0⁆ = suFinTwoBasis 2 from by
        rw [← lie_skew, lie_suFinTwoBasis_zero_one, neg_neg]]; module
  have hdet : ∀ i j : Fin 3, cx i * cy j = cy i * cx j := fun i j ↦ by
    have hk : ∀ k : Fin 3, suFinTwoBasis.repr ⁅x, y⁆ k = 0 := fun k ↦ by simp [hxy]
    rw [hbr] at hk
    have h0 : cx 2 * cy 1 - cx 1 * cy 2 = 0 := by simpa [suFinTwoBasis.repr_self] using hk 0
    have h1 : cx 0 * cy 2 - cx 2 * cy 0 = 0 := by simpa [suFinTwoBasis.repr_self] using hk 1
    have h2 : cx 1 * cy 0 - cx 0 * cy 1 = 0 := by simpa [suFinTwoBasis.repr_self] using hk 2
    fin_cases i <;> fin_cases j <;> dsimp <;> linarith
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, cx i ≠ 0 := by
    by_contra h; push Not at h; exact hx (by rw [hx_eq, h 0, h 1, h 2]; simp)
  exact Submodule.mem_span_singleton.mpr ⟨cy i / cx i, suFinTwoBasis.repr.injective <|
    Finsupp.ext fun j ↦ by
      change (suFinTwoBasis.repr ((cy i / cx i) • x)) j = cy j
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      have := hdet i j; change (cy i / cx i) * cx j = cy j; field_simp [hi]; linarith⟩

/-- The center of $\mathfrak{su}(2)$ is trivial. -/
theorem center_su_fin_two_eq_bot :
    LieAlgebra.center ℝ (LieAlgebra.Unitary.su (Fin 2)) = ⊥ := by
  rw [eq_bot_iff]; intro z hz; rw [LieSubmodule.mem_bot]
  have hcm : ∀ i : Fin 3, ⁅suFinTwoBasis i, z⁆ = 0 :=
    fun i ↦ by rw [← lie_skew, (mem_center_iff ℝ _).mp hz _, neg_zero]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (mem_span_singleton_of_lie_eq_zero_su (suFinTwoBasis.ne_zero 0) (hcm 0))
  have hz1 := hcm 1
  rw [← hc, lie_smul, ← lie_skew (suFinTwoBasis 1), lie_suFinTwoBasis_zero_one, neg_neg,
    smul_eq_zero] at hz1
  exact hz1.elim (fun h ↦ by rw [← hc, h, zero_smul]) (fun h ↦ absurd h (suFinTwoBasis.ne_zero 2))

/-- The real Lie algebra $\mathfrak{su}(2)$ is commutative transitive (CT). -/
theorem isCTLieAlgebra_su_fin_two : IsCTLieAlgebra (LieAlgebra.Unitary.su (Fin 2)) := by
  rw [isCTLieAlgebra_iff]; intro x y z _ hy _ hxy hyz
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
    (mem_span_singleton_of_lie_eq_zero_su hy (by rw [← lie_skew, hxy, neg_zero]))
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (mem_span_singleton_of_lie_eq_zero_su hy hyz)
  rw [← ha, ← hb, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- The non-commuting graph $\Gamma_{\mathfrak{su}(2)}$ is a complete graph. -/
theorem nonCommutingGraph_su_fin_two_eq_top :
    nonCommutingGraph ℝ (LieAlgebra.Unitary.su (Fin 2)) = ⊤ :=
  nonCommutingGraph_eq_top_of_span fun _ _ hx h ↦ mem_span_singleton_of_lie_eq_zero_su hx h

/-- The Killing form of $\mathfrak{su}(2)$ is strictly negative definite. -/
theorem killingForm_su_fin_two_neg {x : LieAlgebra.Unitary.su (Fin 2)} (hx : x ≠ 0) :
    killingForm ℝ (LieAlgebra.Unitary.su (Fin 2)) x x < 0 := by
  refine lt_of_le_of_ne (LieAlgebra.Unitary.killingForm_self_nonpos_of_le_u
    (LieAlgebra.Unitary.su_le_u (Fin 2)) x) fun h0 ↦ hx ?_
  rwa [LieAlgebra.Unitary.killingForm_self_eq_zero_iff_of_le_u
    (LieAlgebra.Unitary.su_le_u (Fin 2)) x, center_su_fin_two_eq_bot, LieSubmodule.mem_bot] at h0
end SuTwo

section SlTwoModels
private lemma nilpotent_ad_single (K : Type*) [Field K]
    (y : LieAlgebra.SpecialLinear.sl (Fin 2) K) :
    ⁅LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : K),
      ⁅LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : K),
        ⁅LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : K), y⁆⁆⁆ = 0 :=
  Subtype.ext <| by
    simp only [LieSubalgebra.coe_bracket, Ring.lie_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma center_sl_fin_two_eq_bot (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    LieAlgebra.center K (LieAlgebra.SpecialLinear.sl (Fin 2) K) = ⊥ := by
  rw [eq_bot_iff]; intro z hz; rw [LieSubmodule.mem_bot]; let b := TauCeti.slFinTwoBasis K
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (LieAlgebra.SpecialLinear.mem_span_singleton_of_lie_eq_zero h2 (b.ne_zero 0)
      (by rw [← lie_skew, (mem_center_iff K _).mp hz _, neg_zero]))
  have hz2 : ⁅b 2, z⁆ = 0 := by rw [← lie_skew, (mem_center_iff K _).mp hz _, neg_zero]
  rw [← hc, lie_smul, TauCeti.lie_slFinTwoBasis_two_zero, smul_smul, smul_eq_zero] at hz2
  exact hz2.elim (fun hc2 ↦ by rw [← hc, (mul_eq_zero.mp hc2).resolve_right h2, zero_smul])
    (fun h0 ↦ absurd h0 (b.ne_zero 0))

/-- The non-commuting graph $\Gamma_{\mathfrak{sl}_2(\mathbb{R})}$ is a complete graph. -/
theorem nonCommutingGraph_sl_fin_two_real_eq_top :
    nonCommutingGraph ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) = ⊤ :=
  nonCommutingGraph_eq_top_of_span fun _ _ hx h ↦
    LieAlgebra.SpecialLinear.mem_span_singleton_of_lie_eq_zero (by norm_num) hx h

/-- The Killing form of $\mathfrak{sl}_2(\mathbb{R})$ takes a nonnegative value on a nonzero
element. -/
theorem exists_killingForm_nonneg_sl_fin_two_real :
    ∃ x : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ,
      x ≠ 0 ∧ 0 ≤ killingForm ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) x x := by
  let e := LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℝ)
  refine ⟨e, fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0)
    (by simpa [e] using congrArg (fun a ↦ a.val 0 1) h0), ?_⟩
  have hnil : ((LieAlgebra.ad ℝ _ e).comp (LieAlgebra.ad ℝ _ e)) ^ 2 = 0 := LinearMap.ext fun y ↦ by
    change ⁅e, ⁅e, ⁅e, ⁅e, y⁆⁆⁆⁆ = 0; rw [nilpotent_ad_single ℝ y, lie_zero]
  rw [killingForm_apply_apply, (LinearMap.isNilpotent_trace_of_isNilpotent ⟨2, hnil⟩).eq_zero]

/-- $\mathfrak{sl}_2(\mathbb{C})_{\mathbb{R}}$ is commutative transitive (CT). -/
theorem isCTLieAlgebra_restrictScalars_sl_fin_two_complex :
    IsCTLieAlgebra (RestrictScalars ℝ ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) := by
  rw [isCTLieAlgebra_iff]; intro x y z hx hy hz hxy hyz
  let eqv := RestrictScalars.addEquiv ℝ ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
  have nz : ∀ w, w ≠ 0 → eqv w ≠ 0 := fun w hw h ↦ hw (eqv.injective (h.trans (map_zero _).symm))
  exact (isCTLieAlgebra_iff _).mp (isCTLieAlgebra_sl_fin_two ℂ (by norm_num))
    (eqv x) (eqv y) (eqv z) (nz x hx) (nz y hy) (nz z hz) hxy hyz

/-- $\mathfrak{sl}_2(\mathbb{C})_{\mathbb{R}}$ is non-abelian. -/
theorem not_isLieAbelian_restrictScalars_sl_fin_two_complex :
    ¬ IsLieAbelian (RestrictScalars ℝ ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) := fun hab ↦
  not_isLieAbelian_sl_fin_two ℂ ⟨fun x y ↦ hab.trivial
    ((RestrictScalars.addEquiv ℝ ℂ _).symm x) ((RestrictScalars.addEquiv ℝ ℂ _).symm y)⟩

private lemma center_restrictScalars_sl_fin_two_complex_eq_bot :
    LieAlgebra.center ℝ (RestrictScalars ℝ ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) = ⊥ := by
  rw [eq_bot_iff]; intro z hz; rw [LieSubmodule.mem_bot]
  have hzC : RestrictScalars.addEquiv ℝ ℂ _ z ∈
      LieAlgebra.center ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) := (mem_center_iff ℂ _).mpr
    fun y ↦ (mem_center_iff ℝ _).mp hz ((RestrictScalars.addEquiv ℝ ℂ _).symm y)
  rw [center_sl_fin_two_eq_bot ℂ (by norm_num), LieSubmodule.mem_bot] at hzC
  exact (RestrictScalars.addEquiv ℝ ℂ _).injective (hzC.trans (map_zero _).symm)

/-- The non-commuting graph $\Gamma_{\mathfrak{sl}_2(\mathbb{C})_{\mathbb{R}}}$ is not complete. -/
theorem nonCommutingGraph_restrictScalars_sl_fin_two_complex_ne_top :
    nonCommutingGraph ℝ (RestrictScalars ℝ ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) ≠ ⊤ := by
  intro htop; rw [nonCommutingGraph_eq_top_iff] at htop
  let eqv := RestrictScalars.addEquiv ℝ ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
  let e := eqv.symm (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ))
  let ie := eqv.symm (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one Complex.I)
  have heZ : e ∉ LieAlgebra.center ℝ _ := by
    rw [center_restrictScalars_sl_fin_two_complex_eq_bot, LieSubmodule.mem_bot]
    exact fun h0 ↦ by simpa [e] using congrArg (fun w ↦ (eqv w).val 0 1) h0
  have hie_mem : ie ∈ (centralizerElem ℝ _ e).toSubmodule := (mem_centralizerElem ℝ _).mpr <| by
    apply Subtype.ext; change (eqv ie).val * (eqv e).val - (eqv e).val * (eqv ie).val = 0
    ext i j; fin_cases i <;> fin_cases j <;> simp [eqv, ie, e]
  rw [htop e heZ, center_restrictScalars_sl_fin_two_complex_eq_bot,
    LieSubmodule.bot_toSubmodule, sup_bot_eq, Submodule.mem_span_singleton] at hie_mem
  obtain ⟨r, hr⟩ := hie_mem; have h01 := congrArg (fun w ↦ (eqv w).val 0 1) hr
  simp only [ie, e, eqv, RestrictScalars.addEquiv_map_smul, Complex.coe_algebraMap,
    AddEquiv.apply_symm_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul] at h01
  simpa using congrArg Complex.im h01

/-- The Killing form of $\mathfrak{sl}_2(\mathbb{C})_{\mathbb{R}}$ takes a nonnegative value on a
nonzero element. -/
theorem exists_killingForm_nonneg_restrictScalars_sl_fin_two_complex :
    ∃ x : RestrictScalars ℝ ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ),
      x ≠ 0 ∧ 0 ≤ killingForm ℝ
        (RestrictScalars ℝ ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) x x := by
  let eqv := RestrictScalars.addEquiv ℝ ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
  let e := eqv.symm (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ))
  refine ⟨e, fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0)
    (by simpa [e] using congrArg (fun a ↦ (eqv a).val 0 1) h0), ?_⟩
  have hnil : ((LieAlgebra.ad ℝ _ e).comp (LieAlgebra.ad ℝ _ e)) ^ 2 = 0 := LinearMap.ext fun y ↦ by
    apply eqv.injective; change ⁅eqv e, ⁅eqv e, ⁅eqv e, ⁅eqv e, eqv y⁆⁆⁆⁆ = 0
    rw [show eqv e = LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ) from
      eqv.apply_symm_apply _, nilpotent_ad_single ℂ _]
  rw [killingForm_apply_apply, (LinearMap.isNilpotent_trace_of_isNilpotent ⟨2, hnil⟩).eq_zero]
end SlTwoModels

end Models

section Complexification

open scoped TensorProduct

/-- Real-part projection $\mathbb{C} \otimes_{\mathbb{R}} L \to L$. -/
noncomputable def reMap (L : Type*) [AddCommGroup L] [Module ℝ L] : ℂ ⊗[ℝ] L →ₗ[ℝ] L :=
  TensorProduct.lift (Complex.reLm.smulRight (LinearMap.id : L →ₗ[ℝ] L))

/-- Imaginary-part projection $\mathbb{C} \otimes_{\mathbb{R}} L \to L$. -/
noncomputable def imMap (L : Type*) [AddCommGroup L] [Module ℝ L] : ℂ ⊗[ℝ] L →ₗ[ℝ] L :=
  TensorProduct.lift (Complex.imLm.smulRight (LinearMap.id : L →ₗ[ℝ] L))

/-- Complex conjugation on $\mathbb{C} \otimes_{\mathbb{R}} L$ as a real Lie homomorphism. -/
noncomputable def conjLieHom (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    ℂ ⊗[ℝ] L →ₗ⁅ℝ⁆ ℂ ⊗[ℝ] L :=
  LieAlgebra.ExtendScalars.map Complex.conjAe.toAlgHom LieHom.id

section Mod
variable {L : Type*} [AddCommGroup L] [Module ℝ L]

/-- Evaluation of `reMap` on a pure tensor. -/
@[simp] theorem reMap_tmul (c : ℂ) (x : L) : reMap L (c ⊗ₜ[ℝ] x) = c.re • x := by simp [reMap]

/-- Evaluation of `imMap` on a pure tensor. -/
@[simp] theorem imMap_tmul (c : ℂ) (x : L) : imMap L (c ⊗ₜ[ℝ] x) = c.im • x := by simp [imMap]

/-- Decomposition of an element of $\mathbb{C} \otimes_{\mathbb{R}} L$ into real and imaginary
parts. -/
theorem eq_tmul_reMap_add_I_tmul_imMap (z : ℂ ⊗[ℝ] L) :
    z = 1 ⊗ₜ[ℝ] reMap L z + Complex.I ⊗ₜ[ℝ] imMap L z :=
  z.inductionOn (fun c x ↦ by
    have hc : c = c.re • (1 : ℂ) + c.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hc, TensorProduct.add_tmul, TensorProduct.smul_tmul, TensorProduct.smul_tmul]
    simp) fun _ _ ha hb ↦ by
      rw [map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add]
      (conv_lhs => rw [ha, hb]); abel

/-- Real part of a complex scalar multiple in $\mathbb{C} \otimes_{\mathbb{R}} L$. -/
theorem reMap_smul_eq (c : ℂ) (a : ℂ ⊗[ℝ] L) :
    reMap L (c • a) = c.re • reMap L a - c.im • imMap L a := by
  conv_lhs => rw [eq_tmul_reMap_add_I_tmul_imMap a]
  simp [smul_add, TensorProduct.smul_tmul', sub_eq_add_neg, neg_smul]

/-- Imaginary part of a complex scalar multiple in $\mathbb{C} \otimes_{\mathbb{R}} L$. -/
theorem imMap_smul_eq (c : ℂ) (a : ℂ ⊗[ℝ] L) :
    imMap L (c • a) = c.re • imMap L a + c.im • reMap L a := by
  conv_lhs => rw [eq_tmul_reMap_add_I_tmul_imMap a]
  simp [smul_add, TensorProduct.smul_tmul', add_comm]

/-- Injectivity of the real embedding $x \mapsto 1 \otimes x$ into
$\mathbb{C} \otimes_{\mathbb{R}} L$. -/
theorem tmul_injective : Function.Injective (fun x : L ↦ (1 : ℂ) ⊗ₜ[ℝ] x) :=
  fun _ _ h ↦ by simpa using congrArg (reMap L) h

private lemma tmul_real_smul (r : ℝ) (x : L) :
    (1 : ℂ) ⊗ₜ[ℝ] (r • x) = (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] x) := by
  rw [← TensorProduct.smul_tmul, Complex.real_smul, ← smul_eq_mul, TensorProduct.smul_tmul']

/-- Complex dimension of $\mathbb{C} \otimes_{\mathbb{R}} L$ equals real dimension of $L$. -/
theorem finrank_complexification [FiniteDimensional ℝ L] :
    Module.finrank ℂ (ℂ ⊗[ℝ] L) = Module.finrank ℝ L := by
  let e : (ℂ ⊗[ℝ] L) ≃ₗ[ℝ] (L × L) :=
    { toFun z := (reMap L z, imMap L z), map_add' _ _ := by simp, map_smul' _ _ := by simp
      invFun p := 1 ⊗ₜ[ℝ] p.1 + Complex.I ⊗ₜ[ℝ] p.2
      left_inv z := (eq_tmul_reMap_add_I_tmul_imMap z).symm, right_inv p := by ext <;> simp }
  have h1 := LinearEquiv.finrank_eq e; rw [Module.finrank_prod, ← two_mul] at h1
  have h2 := Module.finrank_mul_finrank ℝ ℂ (ℂ ⊗[ℝ] L); rw [Complex.finrank_real_complex] at h2
  omega
end Mod

section Lie
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Real part of a Lie bracket in $\mathbb{C} \otimes_{\mathbb{R}} L$. -/
theorem reMap_bracket (z w : ℂ ⊗[ℝ] L) :
    reMap L ⁅z, w⁆ = ⁅reMap L z, reMap L w⁆ - ⁅imMap L z, imMap L w⁆ := by
  conv_lhs => rw [eq_tmul_reMap_add_I_tmul_imMap z, eq_tmul_reMap_add_I_tmul_imMap w]
  simp [add_lie, lie_add, sub_eq_add_neg, neg_smul]

/-- Imaginary part of a Lie bracket in $\mathbb{C} \otimes_{\mathbb{R}} L$. -/
theorem imMap_bracket (z w : ℂ ⊗[ℝ] L) :
    imMap L ⁅z, w⁆ = ⁅reMap L z, imMap L w⁆ + ⁅imMap L z, reMap L w⁆ := by
  conv_lhs => rw [eq_tmul_reMap_add_I_tmul_imMap z, eq_tmul_reMap_add_I_tmul_imMap w]
  simp [add_lie, lie_add, add_comm]

/-- Action of `conjLieHom` on a pure tensor. -/
@[simp] theorem conjLieHom_tmul (c : ℂ) (x : L) :
    conjLieHom L (c ⊗ₜ[ℝ] x) = star c ⊗ₜ[ℝ] x := by
  simp [conjLieHom]

/-- `conjLieHom` is an involution. -/
@[simp] theorem conjLieHom_conjLieHom (z : ℂ ⊗[ℝ] L) :
    conjLieHom L (conjLieHom L z) = z :=
  z.inductionOn (fun _ _ ↦ by simp) (fun _ _ ha hb ↦ by rw [map_add, map_add, ha, hb])

/-- Conjugate-linearity of `conjLieHom`. -/
@[simp] theorem conjLieHom_smul (c : ℂ) (z : ℂ ⊗[ℝ] L) :
    conjLieHom L (c • z) = star c • conjLieHom L z :=
  z.inductionOn (fun _ _ ↦ by simp [TensorProduct.smul_tmul'])
    (fun _ _ ha hb ↦ by rw [smul_add, map_add, ha, hb, ← smul_add, map_add])

/-- Real part is invariant under `conjLieHom`. -/
@[simp] theorem reMap_conjLieHom (z : ℂ ⊗[ℝ] L) : reMap L (conjLieHom L z) = reMap L z :=
  z.inductionOn (fun _ _ ↦ by simp) (fun _ _ ha hb ↦ by rw [map_add, map_add, map_add, ha, hb])

/-- Imaginary part is negated by `conjLieHom`. -/
@[simp] theorem imMap_conjLieHom (z : ℂ ⊗[ℝ] L) : imMap L (conjLieHom L z) = -imMap L z :=
  z.inductionOn (fun _ _ ↦ by simp [neg_smul])
    (fun _ _ ha hb ↦ by rw [map_add, map_add, map_add, ha, hb, neg_add])

/-- Sum of an element and its conjugate in $\mathbb{C} \otimes_{\mathbb{R}} L$. -/
theorem add_conjLieHom_eq_tmul (z : ℂ ⊗[ℝ] L) :
    z + conjLieHom L z = 1 ⊗ₜ[ℝ] ((2 : ℝ) • reMap L z) := by
  conv_lhs => rw [eq_tmul_reMap_add_I_tmul_imMap z]
  rw [map_add, conjLieHom_tmul, conjLieHom_tmul, star_one, Complex.star_def, Complex.conj_I,
    add_add_add_comm, ← TensorProduct.tmul_add, ← TensorProduct.add_tmul, add_neg_cancel,
    TensorProduct.zero_tmul, add_zero, ← two_smul ℝ]
end Lie

end Complexification

section CaseOne

open scoped TensorProduct

/-- Direct-product decomposition from two complementary Lie ideals. -/
private noncomputable def lieProdEquivOfIsCompl {K L : Type*} [CommRing K] [LieRing L]
    [LieAlgebra K L] (I J : LieIdeal K L) (hc : IsCompl I J) : (I × J) ≃ₗ⁅K⁆ L :=
  { Submodule.prodEquivOfIsCompl I.toSubmodule J.toSubmodule
      (LieSubmodule.isCompl_toSubmodule.mpr hc) with
    map_lie' {x y} := by
      have hIJ : ∀ (a : I) (b : J), ⁅(a : L), (b : L)⁆ = 0 := fun a b ↦ by
        have hmem : ⁅(a : L), (b : L)⁆ ∈ (I ⊓ J : LieIdeal K L) :=
          ⟨by rw [← lie_skew]; exact I.neg_mem (I.lie_mem a.2), J.lie_mem b.2⟩
        rw [hc.disjoint.eq_bot] at hmem
        exact (LieSubmodule.mem_bot (R := K) _).mp hmem
      change (⁅x.1, y.1⁆ : L) + ⁅x.2, y.2⁆ = ⁅(x.1 : L) + x.2, (y.1 : L) + y.2⁆
      rw [add_lie, lie_add, lie_add, hIJ x.1 y.2, ← lie_skew (x.2 : L), hIJ y.1 x.2,
        neg_zero, add_zero, zero_add]; rfl }

/-- A non-abelian real semisimple CT Lie algebra is simple. -/
theorem isSimple_of_isSemisimple_of_isCT {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] [LieAlgebra.IsSemisimple ℝ L]
    (hna : ¬ IsLieAbelian L) (hCT : IsCTLieAlgebra L) : LieAlgebra.IsSimple ℝ L where
  non_abelian := hna
  eq_bot_or_eq_top I := by
    have hZ : LieAlgebra.center ℝ L = ⊥ := eq_bot_iff.mpr ((LieAlgebra.center_le_radical ℝ L).trans
      (LieAlgebra.IsSemisimple.instHasTrivialRadical (R := ℝ) (L := L)).radical_eq_bot.le)
    have hIndec := (isCTLieAlgebra_and_directlyIndecomposable_of_iso.{0, _, 0, _, _, _}
      ℝ L hZ hna hCT SimpleGraph.Iso.refl).2
    have hc := I.isCompl_killingCompl
    have ofSub : ∀ {K : LieIdeal ℝ L}, Subsingleton K → K = ⊥ := fun _ ↦ eq_bot_iff.mpr fun x hx ↦
      by rw [LieSubmodule.mem_bot]; exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : _) 0)
    exact ((isDirectlyIndecomposableLieAlgebra_iff ℝ L).mp hIndec I I.killingCompl
      ⟨(lieProdEquivOfIsCompl I I.killingCompl hc).symm⟩).elim (fun h ↦ Or.inl (ofSub h))
      (fun h ↦ Or.inr <| by have hsup := hc.sup_eq_top; rwa [ofSub h, sup_bot_eq] at hsup)

/-- A Lie algebra equivalence maps zero to zero. -/
theorem lieEquiv_map_zero {K L L' : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [LieRing L'] [LieAlgebra K L'] (e : L ≃ₗ⁅K⁆ L') : e 0 = 0 := e.toLinearEquiv.map_zero

/-- A Lie algebra equivalence preserves scalar multiplication. -/
theorem lieEquiv_map_smul {K L L' : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [LieRing L'] [LieAlgebra K L'] (e : L ≃ₗ⁅K⁆ L') (c : K) (x : L) :
    e (c • x) = c • e x := e.toLinearEquiv.map_smul c x

private noncomputable def restrictScalarsLieEquiv {A B : Type*} [LieRing A] [LieAlgebra ℂ A]
    [LieRing B] [LieAlgebra ℂ B] (e : A ≃ₗ⁅ℂ⁆ B) :
    RestrictScalars ℝ ℂ A ≃ₗ⁅ℝ⁆ RestrictScalars ℝ ℂ B where
  toFun w := (RestrictScalars.addEquiv ℝ ℂ B).symm (e (RestrictScalars.addEquiv ℝ ℂ A w))
  invFun z := (RestrictScalars.addEquiv ℝ ℂ A).symm (e.symm (RestrictScalars.addEquiv ℝ ℂ B z))
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' _ _ := by simp
  map_smul' r x := by
    change (RestrictScalars.addEquiv ℝ ℂ B).symm
      (e ((algebraMap ℝ ℂ r) • RestrictScalars.addEquiv ℝ ℂ A x)) = _
    rw [lieEquiv_map_smul, algebraMap_smul]; rfl
  map_lie' {x y} := by
    change (RestrictScalars.addEquiv ℝ ℂ B).symm
      (e ⁅RestrictScalars.addEquiv ℝ ℂ A x, RestrictScalars.addEquiv ℝ ℂ A y⁆) = _
    rw [LieEquiv.map_lie]; rfl

private lemma isKilling_fst_of_equiv {A B M : Type*} [LieRing A] [LieAlgebra ℂ A]
    [LieRing B] [LieAlgebra ℂ B] [LieRing M] [LieAlgebra ℂ M] [FiniteDimensional ℂ A]
    [FiniteDimensional ℂ M] [LieAlgebra.IsKilling ℂ M] (e : M ≃ₗ⁅ℂ⁆ A × B) :
    LieAlgebra.IsKilling ℂ A :=
  let htr := LieAlgebra.IsKilling.instHasTrivialRadical ℂ M
  have : LieAlgebra.HasTrivialRadical ℂ A :=
    (LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals ℂ A).mpr fun J hJ ↦ by
      let J' : LieIdeal ℂ M :=
        { carrier := { x | (e x).1 ∈ J ∧ (e x).2 = 0 }, zero_mem' := by simp [lieEquiv_map_zero]
          add_mem' {x y} hx hy := ⟨by simpa using J.add_mem hx.1 hy.1, by simp [hx.2, hy.2]⟩
          smul_mem' c {x} hx := by
            change (e (c • x)).1 ∈ J ∧ (e (c • x)).2 = 0; rw [lieEquiv_map_smul]
            exact ⟨J.smul_mem c hx.1, by simp [hx.2]⟩
          lie_mem {x y} hy := by
            change (e ⁅x, y⁆).1 ∈ J ∧ (e ⁅x, y⁆).2 = 0; rw [LieEquiv.map_lie]
            exact ⟨J.lie_mem hy.1, by simp [hy.2]⟩ }
      have hbot := (LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals ℂ M).mp htr J'
        ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext <| e.injective <| Prod.ext
          (by simpa using congrArg Subtype.val (hJ.trivial ⟨(e x).1, hx.1⟩ ⟨(e y).1, hy.1⟩))
          (by simp [hx.2, hy.2])⟩
      rw [eq_bot_iff]; intro a ha; rw [LieSubmodule.mem_bot]
      have haM : e.symm (a, 0) ∈ J' := by simp [J', ha]
      rw [hbot, LieSubmodule.mem_bot] at haM; simpa using congrArg (fun x ↦ (e x).1) haM
  LieAlgebra.HasTrivialRadical.instIsKilling ℂ A

private def realSlice {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (M : LieIdeal ℂ (ℂ ⊗[ℝ] L)) : LieIdeal ℝ L where
  carrier := { x | (1 : ℂ) ⊗ₜ[ℝ] x ∈ M }
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change (1 : ℂ) ⊗ₜ[ℝ] (x + y) ∈ M; rw [TensorProduct.tmul_add]; exact M.add_mem hx hy
  smul_mem' r {x} hx := by
    change (1 : ℂ) ⊗ₜ[ℝ] (r • x) ∈ M; rw [tmul_real_smul]; exact M.smul_mem (r : ℂ) hx
  lie_mem {x y} hy := by
    change (1 : ℂ) ⊗ₜ[ℝ] ⁅x, y⁆ ∈ M
    rw [show (1 : ℂ) ⊗ₜ[ℝ] ⁅x, y⁆ = ⁅(1 : ℂ) ⊗ₜ[ℝ] x, (1 : ℂ) ⊗ₜ[ℝ] y⁆ by simp]
    exact M.lie_mem hy

private lemma eq_zero_of_realSlice_eq_bot {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {M : LieIdeal ℂ (ℂ ⊗[ℝ] L)} (hbot : realSlice M = ⊥) {z : ℂ ⊗[ℝ] L}
    (h1 : z + conjLieHom L z ∈ M) (h2 : Complex.I • z + conjLieHom L (Complex.I • z) ∈ M) :
    z = 0 := by
  have hre0 : (2 : ℝ) • reMap L z ∈ realSlice M := by
    change (1 : ℂ) ⊗ₜ[ℝ] ((2 : ℝ) • reMap L z) ∈ M; rw [← add_conjLieHom_eq_tmul]; exact h1
  have him0 : -(2 : ℝ) • imMap L z ∈ realSlice M := by
    change (1 : ℂ) ⊗ₜ[ℝ] (-(2 : ℝ) • imMap L z) ∈ M
    rw [neg_smul, ← smul_neg, show -imMap L z = reMap L (Complex.I • z) by rw [reMap_smul_eq]; simp,
      ← add_conjLieHom_eq_tmul]; exact h2
  rw [hbot, LieSubmodule.mem_bot] at hre0 him0
  rw [eq_tmul_reMap_add_I_tmul_imMap z, (smul_eq_zero.mp hre0).resolve_left (by norm_num),
    (smul_eq_zero.mp him0).resolve_left (by norm_num), TensorProduct.tmul_zero,
    TensorProduct.tmul_zero, add_zero]

/-- If a real simple CT Lie algebra $L$ has non-simple Killing complexification
$\mathbb{C} \otimes_{\mathbb{R}} L$, then $L \cong \mathfrak{sl}_2(\mathbb{C})_{\mathbb{R}}$. -/
theorem exists_lieEquiv_restrictScalars_sl_fin_two_of_not_isSimple
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (hSimpleL : LieAlgebra.IsSimple ℝ L) [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] L)]
    (hCT : IsCTLieAlgebra L) (hns : ¬ LieAlgebra.IsSimple ℂ (ℂ ⊗[ℝ] L)) :
    Nonempty (L ≃ₗ⁅ℝ⁆ RestrictScalars ℝ ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) := by
  have hna := hSimpleL.non_abelian
  have hnaC : ¬ IsLieAbelian (ℂ ⊗[ℝ] L) := fun hab ↦ hna ⟨fun x y ↦ tmul_injective (by
    simpa using hab.trivial ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y))⟩
  have hnot : ¬ ∀ I : LieIdeal ℂ (ℂ ⊗[ℝ] L), I = ⊥ ∨ I = ⊤ := fun h ↦ hns ⟨h, hnaC⟩
  push Not at hnot; obtain ⟨I, hIbot, hItop⟩ := hnot; let σ := conjLieHom L
  let σI : LieIdeal ℂ (ℂ ⊗[ℝ] L) :=
    { carrier := { z | σ z ∈ I }, zero_mem' := by simp
      add_mem' {a b} ha hb := by change σ (a + b) ∈ I; rw [map_add]; exact I.add_mem ha hb
      smul_mem' c {a} ha := by
        change σ (c • a) ∈ I; rw [conjLieHom_smul]; exact I.smul_mem (star c) ha
      lie_mem {a b} hb := by change σ ⁅a, b⁆ ∈ I; rw [LieHom.map_lie]; exact I.lie_mem hb }
  have hσI : ∀ {x : ℂ ⊗[ℝ] L}, x ∈ I → σ x ∈ σI := fun {x} hx ↦ by
    change σ (σ x) ∈ I; rwa [conjLieHom_conjLieHom]
  have hreal_top : ∀ M : LieIdeal ℂ (ℂ ⊗[ℝ] L), realSlice M = ⊤ → M = ⊤ := fun M hM ↦
    eq_top_iff.mpr fun z _ ↦ z.inductionOn (fun c x ↦ by
      have hx : (1 : ℂ) ⊗ₜ[ℝ] x ∈ M := by change x ∈ realSlice M; rw [hM]; trivial
      rw [← mul_one c, ← smul_eq_mul, ← TensorProduct.smul_tmul']; exact M.smul_mem c hx)
      (fun _ _ ↦ M.add_mem)
  have hinf_bot : I ⊓ σI = ⊥ := by
    have hK₀ : realSlice (I ⊓ σI) = ⊥ := (hSimpleL.eq_bot_or_eq_top _).resolve_right fun h ↦
      hItop (eq_top_iff.mpr fun z _ ↦ ((hreal_top _ h).symm ▸ trivial : z ∈ I ⊓ σI).1)
    rw [eq_bot_iff]; intro z hz; rw [LieSubmodule.mem_bot]
    exact eq_zero_of_realSlice_eq_bot hK₀ ((I ⊓ σI).add_mem hz ⟨hz.2, hσI hz.1⟩)
      ((I ⊓ σI).add_mem ((I ⊓ σI).smul_mem Complex.I hz)
        ⟨((I ⊓ σI).smul_mem Complex.I hz).2, hσI ((I ⊓ σI).smul_mem Complex.I hz).1⟩)
  have hsup_top : I ⊔ σI = ⊤ := hreal_top _ ((hSimpleL.eq_bot_or_eq_top _).resolve_left fun hb ↦ by
    obtain ⟨u, huI, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show I.toSubmodule ≠ ⊥ from fun h ↦ hIbot (LieSubmodule.toSubmodule_injective h))
    have hmk : ∀ v ∈ I, v + σ v ∈ I ⊔ σI := fun v hv ↦
      (I ⊔ σI).add_mem (LieSubmodule.mem_sup_left hv) (LieSubmodule.mem_sup_right (hσI hv))
    exact hu0 (eq_zero_of_realSlice_eq_bot hb (hmk u huI) (hmk _ (I.smul_mem Complex.I huI))))
  let eProd := (lieProdEquivOfIsCompl I σI
    (isCompl_iff.mpr ⟨disjoint_iff.mpr hinf_bot, codisjoint_iff.mpr hsup_top⟩)).symm
  let φ : L →ₗ⁅ℝ⁆ RestrictScalars ℝ ℂ I :=
    { toFun x := (RestrictScalars.addEquiv ℝ ℂ I).symm (eProd ((1 : ℂ) ⊗ₜ[ℝ] x)).1
      map_add' _ _ := by simp [TensorProduct.tmul_add]
      map_smul' r x := by
        change (RestrictScalars.addEquiv ℝ ℂ I).symm (eProd ((1 : ℂ) ⊗ₜ[ℝ] (r • x))).1 = _
        rw [tmul_real_smul, lieEquiv_map_smul]; change (RestrictScalars.addEquiv ℝ ℂ I).symm
          ((algebraMap ℝ ℂ r) • (eProd ((1 : ℂ) ⊗ₜ[ℝ] x)).1) = _; rw [algebraMap_smul]; rfl
      map_lie' {x y} := by
        rw [show (1 : ℂ) ⊗ₜ[ℝ] ⁅x, y⁆ = ⁅(1 : ℂ) ⊗ₜ[ℝ] x, (1 : ℂ) ⊗ₜ[ℝ] y⁆ by simp,
          LieEquiv.map_lie]; rfl }
  let ψ : RestrictScalars ℝ ℂ I → L :=
    fun w ↦ (2 : ℝ) • reMap L (RestrictScalars.addEquiv ℝ ℂ I w : ℂ ⊗[ℝ] L)
  have hleft : Function.LeftInverse ψ φ := fun x ↦ by
    set p := eProd ((1 : ℂ) ⊗ₜ[ℝ] x)
    have hsum : (p.1 : ℂ ⊗[ℝ] L) + (p.2 : ℂ ⊗[ℝ] L) = (1 : ℂ) ⊗ₜ[ℝ] x := eProd.symm_apply_apply _
    have hp_eq : (⟨σ (p.2 : ℂ ⊗[ℝ] L), p.2.2⟩, ⟨σ (p.1 : ℂ ⊗[ℝ] L), hσI p.1.2⟩) = p :=
      eProd.symm.injective (by
        change σ (p.2 : ℂ ⊗[ℝ] L) + σ (p.1 : ℂ ⊗[ℝ] L) = (eProd.symm p : ℂ ⊗[ℝ] L)
        rw [eProd.symm_apply_apply, add_comm, ← map_add, hsum]; simp [σ])
    have hp2 : (p.2 : ℂ ⊗[ℝ] L) = σ (p.1 : ℂ ⊗[ℝ] L) :=
      (congrArg (fun q : I × σI ↦ (q.2 : ℂ ⊗[ℝ] L)) hp_eq).symm
    have h1x : (p.1 : ℂ ⊗[ℝ] L) + σ (p.1 : ℂ ⊗[ℝ] L) = (1 : ℂ) ⊗ₜ[ℝ] x := hp2 ▸ hsum
    rw [add_conjLieHom_eq_tmul] at h1x; simpa [ψ, φ, p] using tmul_injective h1x
  have hright : Function.RightInverse ψ φ := fun w ↦ by
    let u : I := RestrictScalars.addEquiv ℝ ℂ I w
    have h1 : (1 : ℂ) ⊗ₜ[ℝ] ψ w = (u : ℂ ⊗[ℝ] L) + σ (u : ℂ ⊗[ℝ] L) := by
      change (1 : ℂ) ⊗ₜ[ℝ] ((2 : ℝ) • reMap L (u : ℂ ⊗[ℝ] L)) = _; rw [add_conjLieHom_eq_tmul]
    have heProd_add : eProd ((u : ℂ ⊗[ℝ] L) + σ (u : ℂ ⊗[ℝ] L)) = (u, ⟨σ _, hσI u.2⟩) :=
      eProd.symm.injective (by change eProd.symm (eProd _) = _; rw [eProd.symm_apply_apply]; rfl)
    apply (RestrictScalars.addEquiv ℝ ℂ I).injective
    change (eProd ((1 : ℂ) ⊗ₜ[ℝ] ψ w)).1 = u; rw [h1, heProd_add]
  let eLI : L ≃ₗ⁅ℝ⁆ RestrictScalars ℝ ℂ I :=
    { φ with invFun := ψ, left_inv := hleft, right_inv := hright }
  have : LieAlgebra.IsKilling ℂ I := isKilling_fst_of_equiv eProd
  let g : I → L := fun a ↦ eLI.symm ((RestrictScalars.addEquiv ℝ ℂ I).symm a)
  have hg_inj : Function.Injective g :=
    eLI.symm.injective.comp (RestrictScalars.addEquiv ℝ ℂ I).symm.injective
  have hg0 : g 0 = 0 := by simp [g, lieEquiv_map_zero]
  have hg_lie : ∀ u v : I, g ⁅u, v⁆ = ⁅g u, g v⁆ :=
    fun u v ↦ LieEquiv.map_lie eLI.symm _ _
  have hz : ∀ x : I, x ≠ 0 → g x ≠ 0 := fun x hx h0 ↦ hx (hg_inj (h0.trans hg0.symm))
  have hCTI : IsCTLieAlgebra I := (isCTLieAlgebra_iff I).mpr fun a b c ha hb hc hab hbc ↦
    hg_inj <| by
      rw [hg_lie, hg0]
      exact (isCTLieAlgebra_iff L).mp hCT (g a) (g b) (g c) (hz a ha) (hz b hb) (hz c hc)
        (by rw [← hg_lie, hab, hg0]) (by rw [← hg_lie, hbc, hg0])
  have hnaI : ¬ IsLieAbelian I := fun hab ↦ hna ⟨fun x y ↦ eLI.injective (by
    change eLI ⁅x, y⁆ = eLI 0; rw [LieEquiv.map_lie, lieEquiv_map_zero]
    exact hab.trivial (RestrictScalars.addEquiv ℝ ℂ I (eLI x))
      (RestrictScalars.addEquiv ℝ ℂ I (eLI y)))⟩
  obtain ⟨eIC⟩ := nonempty_lieEquiv_sl_fin_two_of_isKilling_of_isCT hnaI hCTI
  exact ⟨eLI.trans (restrictScalarsLieEquiv eIC)⟩

end CaseOne

end Papers.arxiv_2505_00726

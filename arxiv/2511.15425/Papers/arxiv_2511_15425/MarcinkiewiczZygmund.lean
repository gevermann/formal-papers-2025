module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Schäfer, Tino Ullrich, "Beyond
   Tchakaloff Quadrature: Positive Functionals, Frames and Widths", arXiv:2511.15425v1,
   https://arxiv.org/abs/2511.15425v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2511_15425.Quadrature

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Marcinkiewicz–Zygmund Equalities

Formalization of exact `L_p`-Marcinkiewicz–Zygmund equalities for even exponents `p ∈ 2ℕ` on
arbitrary positive measure spaces via Tchakaloff quadrature and effective real dimension under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_15425.conjSubspace`, `effDim_eq_finrank_iff_conjSubspace_eq`,
  `effDim_eq_finrank_iff_conjSubspace_eq_pi`: element-wise conjugation subspace `V̄` and
  characterization `effDim V = dim_𝕜 V ↔ V̄ = V`.
* `Papers.arxiv_2511_15425.sesqProdSubspace`, `conjSubspace_sesqProdSubspace`,
  `integrable_of_mem_sesqProdSubspace`, `finrank_sesqProdSubspace_le_sq`,
  `finrank_sesqProdSubspace_real_le_choose`, `exists_mz_inner_product`,
  `exists_mz_inner_product_real`: sesquilinear product subspace `V^{(2)} = span_𝕜 {f ḡ}`,
  dimension bounds (`n^2` and `(n + 1).choose 2`), and exact inner-product discretization.
* `Papers.arxiv_2511_15425.exists_exact_l2_mz`, `exists_exact_l2_mz_real`,
  `mz_inner_product_iff_l2_norm`: exact `L_2`-Marcinkiewicz–Zygmund equalities and polarization
  equivalence with inner-product discretization.
* `Papers.arxiv_2511_15425.homogPolySubspace`, `homogPolySubspace_eq_of_span_eq`,
  `homogSubspace`, `homogPolySubspace_basis_eq_homogSubspace`, `finrank_homogPolySubspace_le`,
  `sesqProdSubspace_homogPolySubspace_real_eq`, `memLp_two_of_mem_homogPolySubspace`,
  `exists_even_lp_mz`, `exists_even_lp_mz_real`, `exists_even_lp_mz_of_basis`: homogeneous
  polynomial space `W_n`, basis invariance, weak-composition dimension bound, `L_2`-integrability
  via weighted AM–GM, and exact even-`p` `L_p`-Marcinkiewicz–Zygmund equalities.
* `Papers.arxiv_2511_15425.exists_mz_inner_product_sum_eq`, `exists_exact_l2_mz_sum_eq`,
  `exists_even_lp_mz_sum_eq`, `mz_min_nodes_ge_finrank`, `nOptSubspace_exact_lp_mz`:
  finite-measure `(N + 1)`-node variants with weight sum `μ(Ω)`, lower bound `dim_𝕜 V ≤ k` on
  evaluation counts, and sharpness on `nOptSubspace n n`.

## Source correspondence

* `lem:dimensionMZ`: `conjSubspace`, `effDim_eq_finrank_iff_conjSubspace_eq`,
  `effDim_eq_finrank_iff_conjSubspace_eq_pi`.
* `thm:MZ_product_of_functions`: `sesqProdSubspace`, `conjSubspace_sesqProdSubspace`,
  `finrank_sesqProdSubspace_le_sq`, `finrank_sesqProdSubspace_real_le_choose`,
  `exists_mz_inner_product`, `exists_mz_inner_product_real`.
* `cor:exactmz` and polarization remark: `exists_exact_l2_mz`, `exists_exact_l2_mz_real`,
  `mz_inner_product_iff_l2_norm`.
* `eqdef:W_n`, `even_MZ`: `homogPolySubspace`, `homogPolySubspace_eq_of_span_eq`,
  `homogSubspace`, `homogPolySubspace_basis_eq_homogSubspace`, `finrank_homogPolySubspace_le`,
  `sesqProdSubspace_homogPolySubspace_real_eq`, `memLp_two_of_mem_homogPolySubspace`,
  `exists_even_lp_mz`, `exists_even_lp_mz_real`, `exists_even_lp_mz_of_basis`.
* Finite-measure and minimal-node remarks: `exists_mz_inner_product_sum_eq`,
  `exists_exact_l2_mz_sum_eq`, `exists_even_lp_mz_sum_eq`, `mz_min_nodes_ge_finrank`,
  `nOptSubspace_exact_lp_mz`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_15425

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology Function

universe u

/-! ### 1. Element-Wise Conjugation Subspace and Effective Dimension -/

section ConjSubspace

/-- Element-wise complex-conjugate subspace `V̄ = {f : Ω → 𝕜 | star f ∈ V}` of a `𝕜`-subspace `V`
of scalar functions `Ω → 𝕜`. -/
def conjSubspace {Ω 𝕜 : Type*} [RCLike 𝕜]
    (V : Submodule 𝕜 (Ω → 𝕜)) : Submodule 𝕜 (Ω → 𝕜) where
  carrier := {f : Ω → 𝕜 | star f ∈ V}
  add_mem' {a b} ha hb := by change star (a + b) ∈ V; rw [star_add]; exact V.add_mem ha hb
  zero_mem' := by change star (0 : Ω → 𝕜) ∈ V; rw [star_zero]; exact V.zero_mem
  smul_mem' c {f} hf := by change star (c • f) ∈ V; rw [star_smul]; exact V.smul_mem (star c) hf

theorem conjSubspace_def {Ω 𝕜 : Type*} [RCLike 𝕜] (V : Submodule 𝕜 (Ω → 𝕜)) :
    (conjSubspace V : Set (Ω → 𝕜)) = {f : Ω → 𝕜 | star f ∈ V} := by
  rw [conjSubspace]; rfl

@[simp, grind =]
theorem mem_conjSubspace_iff {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)} {f : Ω → 𝕜} :
    f ∈ conjSubspace V ↔ star f ∈ V := by
  rw [← SetLike.mem_coe, conjSubspace_def]; rfl

theorem star_mem_conjSubspace_iff {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    {f : Ω → 𝕜} : star f ∈ conjSubspace V ↔ f ∈ V := by
  rw [mem_conjSubspace_iff, star_star]

/-- The carrier of `conjSubspace V` coincides with the element-wise conjugate image `star '' V`. -/
theorem coe_conjSubspace {Ω 𝕜 : Type*} [RCLike 𝕜] (V : Submodule 𝕜 (Ω → 𝕜)) :
    (conjSubspace V : Set (Ω → 𝕜)) = (star : (Ω → 𝕜) → (Ω → 𝕜)) '' (V : Set (Ω → 𝕜)) := by
  ext f
  simp only [SetLike.mem_coe, mem_conjSubspace_iff, Set.mem_image]
  exact ⟨fun hf ↦ ⟨star f, hf, star_star f⟩, fun ⟨g, hg, hgf⟩ ↦ by subst hgf; simpa using hg⟩

@[simp, grind =]
theorem conjSubspace_conjSubspace {Ω 𝕜 : Type*} [RCLike 𝕜] (V : Submodule 𝕜 (Ω → 𝕜)) :
    conjSubspace (conjSubspace V) = V := by
  ext f; simp

theorem conjSubspace_mono {Ω 𝕜 : Type*} [RCLike 𝕜] {V₁ V₂ : Submodule 𝕜 (Ω → 𝕜)}
    (h : V₁ ≤ V₂) : conjSubspace V₁ ≤ conjSubspace V₂ :=
  fun _ hf ↦ h (mem_conjSubspace_iff.mp hf)

@[simp, grind =]
theorem conjSubspace_real {Ω : Type*} (V : Submodule ℝ (Ω → ℝ)) :
    conjSubspace V = V := by
  ext f; simp

private def complexifiedReSubspace {Ω 𝕜 : Type*} [RCLike 𝕜]
    (V : Submodule 𝕜 (Ω → 𝕜)) : Submodule 𝕜 (Ω → 𝕜) where
  carrier := {f : Ω → 𝕜 | reFun f ∈ reSubspace V ∧ imFun f ∈ reSubspace V}
  add_mem' {a b} ha hb :=
    ⟨by change reFun (a + b) ∈ _; rw [reFun_add]; exact (reSubspace V).add_mem ha.1 hb.1,
     by change imFun (a + b) ∈ _; rw [imFun_add]; exact (reSubspace V).add_mem ha.2 hb.2⟩
  zero_mem' :=
    ⟨by change reFun 0 ∈ _; rw [reFun_zero]; exact (reSubspace V).zero_mem,
     by change imFun 0 ∈ _; rw [imFun_zero]; exact (reSubspace V).zero_mem⟩
  smul_mem' c {f} hf :=
    ⟨by change reFun (c • f) ∈ _
        rw [show reFun (c • f) = RCLike.re c • reFun f - RCLike.im c • imFun f by
          ext x; simp [RCLike.mul_re]]
        exact (reSubspace V).sub_mem ((reSubspace V).smul_mem _ hf.1)
          ((reSubspace V).smul_mem _ hf.2),
     by change imFun (c • f) ∈ _
        rw [show imFun (c • f) = RCLike.re c • imFun f + RCLike.im c • reFun f by
          ext x; simp [RCLike.mul_im, add_comm]]
        exact (reSubspace V).add_mem ((reSubspace V).smul_mem _ hf.2)
          ((reSubspace V).smul_mem _ hf.1)⟩

private lemma le_complexifiedReSubspace {Ω 𝕜 : Type*} [RCLike 𝕜] (V : Submodule 𝕜 (Ω → 𝕜)) :
    V ≤ complexifiedReSubspace V :=
  fun _ hf ↦ ⟨reFun_mem_reSubspace hf, imFun_mem_reSubspace hf⟩

private lemma conjSubspace_complexifiedReSubspace {Ω 𝕜 : Type*} [RCLike 𝕜]
    (V : Submodule 𝕜 (Ω → 𝕜)) :
    conjSubspace (complexifiedReSubspace V) = complexifiedReSubspace V := by
  ext f
  simp only [mem_conjSubspace_iff, complexifiedReSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  rw [show reFun (star f) = reFun f by ext x; simp, show imFun (star f) = -imFun f by ext x; simp]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by simpa using (reSubspace V).neg_mem h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, (reSubspace V).neg_mem h2⟩⟩

private lemma complexifiedReSubspace_eq_span_basis {Ω 𝕜 : Type*} [RCLike 𝕜]
    (V : Submodule 𝕜 (Ω → 𝕜)) [FiniteDimensional 𝕜 V] :
    let b := Module.finBasis ℝ (reSubspace V)
    let bK : Fin (Module.finrank ℝ (reSubspace V)) → Ω → 𝕜 := fun i x ↦ ((b i : Ω → ℝ) x : 𝕜)
    LinearIndependent 𝕜 bK ∧ complexifiedReSubspace V = Submodule.span 𝕜 (Set.range bK) := by
  let b := Module.finBasis ℝ (reSubspace V)
  let bK : Fin (Module.finrank ℝ (reSubspace V)) → Ω → 𝕜 := fun i x ↦ ((b i : Ω → ℝ) x : 𝕜)
  have hli : LinearIndependent 𝕜 bK := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hre : ∑ j, RCLike.re (c j) • b j = 0 := Subtype.ext <| funext fun x ↦ by
      simpa [bK, Finset.sum_apply, RCLike.mul_re] using congrArg RCLike.re (congr_fun hc x)
    have him : ∑ j, RCLike.im (c j) • b j = 0 := Subtype.ext <| funext fun x ↦ by
      simpa [bK, Finset.sum_apply, RCLike.mul_im] using congrArg RCLike.im (congr_fun hc x)
    exact RCLike.ext
      (by simpa using Fintype.linearIndependent_iff.mp b.linearIndependent _ hre i)
      (by simpa using Fintype.linearIndependent_iff.mp b.linearIndependent _ him i)
  refine ⟨hli, le_antisymm (fun f hf ↦ ?_) (Submodule.span_le.mpr ?_)⟩
  · have hfeq : f = ∑ i, ((b.repr ⟨reFun f, hf.1⟩ i : 𝕜) +
        (b.repr ⟨imFun f, hf.2⟩ i : 𝕜) * RCLike.I) • bK i := by
      ext x
      have hxre : reFun f x = ∑ i, b.repr ⟨reFun f, hf.1⟩ i * (b i : Ω → ℝ) x := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul] using
          congr_fun (congrArg Subtype.val (b.sum_repr ⟨reFun f, hf.1⟩).symm) x
      have hxim : imFun f x = ∑ i, b.repr ⟨imFun f, hf.2⟩ i * (b i : Ω → ℝ) x := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul] using
          congr_fun (congrArg Subtype.val (b.sum_repr ⟨imFun f, hf.2⟩).symm) x
      calc
        f x = (reFun f x : 𝕜) + (imFun f x : 𝕜) * RCLike.I := by
          simp only [reFun_apply, imFun_apply]; exact (RCLike.re_add_im (f x)).symm
        _ = _ := by
          rw [hxre, hxim]; push_cast
          rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by simp only [bK, Pi.smul_apply, smul_eq_mul]; ring
    rw [hfeq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    exact ⟨by rw [show reFun (bK i) = (b i : Ω → ℝ) by ext x; simp [bK]]; exact (b i).2,
      by rw [show imFun (bK i) = 0 by ext x; simp [bK]]; exact (reSubspace V).zero_mem⟩

/-- The effective real dimension `effDim V` of a finite-dimensional `𝕜`-subspace `V` of `Ω → 𝕜`
coincides with `Module.finrank 𝕜 V` if and only if `V` is closed under element-wise conjugation
(`conjSubspace V = V`). -/
theorem effDim_eq_finrank_iff_conjSubspace_eq {Ω 𝕜 : Type*} [RCLike 𝕜]
    (V : Submodule 𝕜 (Ω → 𝕜)) [FiniteDimensional 𝕜 V] :
    effDim V = Module.finrank 𝕜 V ↔ conjSubspace V = V := by
  obtain ⟨hli, hspan⟩ := complexifiedReSubspace_eq_span_basis V
  let b := Module.finBasis ℝ (reSubspace V)
  let bK : Fin (Module.finrank ℝ (reSubspace V)) → Ω → 𝕜 := fun i x ↦ ((b i : Ω → ℝ) x : 𝕜)
  have hfin_W : FiniteDimensional 𝕜 (complexifiedReSubspace V) :=
    hspan ▸ FiniteDimensional.span_of_finite 𝕜 (Set.finite_range bK)
  have hdim_W : Module.finrank 𝕜 (complexifiedReSubspace V) = effDim V := by
    rw [hspan, finrank_span_eq_card hli, Fintype.card_fin, effDim_def]
  constructor
  · intro hdim
    rw [Submodule.eq_of_le_of_finrank_eq (le_complexifiedReSubspace V)
      (hdim.symm.trans hdim_W.symm), conjSubspace_complexifiedReSubspace]
  · intro hconj
    have hre_in_V : ∀ g ∈ reSubspace V, (fun ω ↦ (g ω : 𝕜)) ∈ V := by
      intro g hg
      rcases mem_reSubspace_iff.mp hg with ⟨h, hh, rfl⟩
      have hstar : star h ∈ V := hconj ▸ star_mem_conjSubspace_iff.mpr hh
      have hhalf : (fun ω ↦ (reFun h ω : 𝕜)) = (2 : 𝕜)⁻¹ • (h + star h) := by
        ext ω; simp only [reFun_apply, Pi.smul_apply, Pi.add_apply, Pi.star_apply, smul_eq_mul]
        have hadd : h ω + star (h ω) = 2 * (RCLike.re (h ω) : 𝕜) := by
          simpa [RCLike.star_def] using RCLike.add_conj (h ω)
        rw [hadd, inv_mul_cancel_left₀ (two_ne_zero' 𝕜)]
      exact hhalf ▸ V.smul_mem _ (V.add_mem hh hstar)
    have hW_le_V : complexifiedReSubspace V ≤ V := fun f hf ↦ by
      have hf_eq : f = (fun ω ↦ (reFun f ω : 𝕜)) +
          (RCLike.I : 𝕜) • (fun ω ↦ (imFun f ω : 𝕜)) := by
        ext ω; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, reFun_apply, imFun_apply]
        rw [mul_comm (RCLike.I : 𝕜), RCLike.re_add_im]
      exact hf_eq ▸ V.add_mem (hre_in_V _ hf.1) (V.smul_mem _ (hre_in_V _ hf.2))
    rw [← hdim_W, le_antisymm hW_le_V (le_complexifiedReSubspace V)]

/-- Coordinate-space specialization: for any `𝕜`-subspace `V` of `Fin n → 𝕜`,
`effDim V = Module.finrank 𝕜 V ↔ conjSubspace V = V`. -/
theorem effDim_eq_finrank_iff_conjSubspace_eq_pi {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (V : Submodule 𝕜 (Fin n → 𝕜)) :
    effDim V = Module.finrank 𝕜 V ↔ conjSubspace V = V :=
  effDim_eq_finrank_iff_conjSubspace_eq V

end ConjSubspace

/-! ### 2. Sesquilinear Product Space and Inner-Product Discretization -/

section SesqProdAndL2

/-- Sesquilinear product subspace `V^{(2)} = span_𝕜 {f · ḡ | f, g ∈ V}` of `Ω → 𝕜`. -/
def sesqProdSubspace {Ω 𝕜 : Type*} [RCLike 𝕜]
    (V : Submodule 𝕜 (Ω → 𝕜)) : Submodule 𝕜 (Ω → 𝕜) :=
  Submodule.span 𝕜 {h : Ω → 𝕜 | ∃ f ∈ V, ∃ g ∈ V, h = fun ω ↦ f ω * star (g ω)}

theorem sesqProdSubspace_def {Ω 𝕜 : Type*} [RCLike 𝕜] (V : Submodule 𝕜 (Ω → 𝕜)) :
    sesqProdSubspace V =
      Submodule.span 𝕜 {h : Ω → 𝕜 | ∃ f ∈ V, ∃ g ∈ V, h = fun ω ↦ f ω * star (g ω)} := by
  rw [sesqProdSubspace]

theorem mul_star_mem_sesqProdSubspace {Ω 𝕜 : Type*} [RCLike 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    {f g : Ω → 𝕜} (hf : f ∈ V) (hg : g ∈ V) :
    (fun ω ↦ f ω * star (g ω)) ∈ sesqProdSubspace V := by
  rw [sesqProdSubspace_def]
  exact Submodule.subset_span ⟨f, hf, g, hg, rfl⟩

/-- The sesquilinear product space `sesqProdSubspace V` is closed under element-wise conjugation.
-/
@[simp, grind =]
theorem conjSubspace_sesqProdSubspace {Ω 𝕜 : Type*} [RCLike 𝕜]
    (V : Submodule 𝕜 (Ω → 𝕜)) :
    conjSubspace (sesqProdSubspace V) = sesqProdSubspace V := by
  have hle : sesqProdSubspace V ≤ conjSubspace (sesqProdSubspace V) := by
    rw [sesqProdSubspace_def]; refine Submodule.span_le.mpr ?_
    rintro _ ⟨f, hf, g, hg, rfl⟩
    rw [SetLike.mem_coe, mem_conjSubspace_iff,
      show star (fun ω ↦ f ω * star (g ω)) = fun ω ↦ g ω * star (f ω) by ext ω; simp [mul_comm]]
    exact mul_star_mem_sesqProdSubspace hg hf
  exact le_antisymm
    ((conjSubspace_mono hle).trans_eq (conjSubspace_conjSubspace (sesqProdSubspace V))) hle

private lemma sesqProdSubspace_eq_span_basis {Ω 𝕜 : Type*} [RCLike 𝕜]
    (V : Submodule 𝕜 (Ω → 𝕜)) {n : ℕ} (b : Module.Basis (Fin n) 𝕜 V) :
    sesqProdSubspace V = Submodule.span 𝕜
      (Set.range fun p : Fin n × Fin n ↦ fun ω ↦ (b p.1 : Ω → 𝕜) ω * star ((b p.2 : Ω → 𝕜) ω)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨p, hp⟩ ↦
    hp ▸ mul_star_mem_sesqProdSubspace (b p.1).2 (b p.2).2)
  rw [sesqProdSubspace_def]; refine Submodule.span_le.mpr ?_
  rintro _ ⟨f, hf, g, hg, rfl⟩
  let cf := b.repr ⟨f, hf⟩
  let cg := b.repr ⟨g, hg⟩
  have hf_eq : ∀ ω, f ω = ∑ i : Fin n, cf i * (b i : Ω → 𝕜) ω := fun ω ↦ by
    simpa only [cf, Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using congr_fun (congrArg Subtype.val (b.sum_repr ⟨f, hf⟩).symm) ω
  have hg_eq : ∀ ω, g ω = ∑ j : Fin n, cg j * (b j : Ω → 𝕜) ω := fun ω ↦ by
    simpa only [cg, Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using congr_fun (congrArg Subtype.val (b.sum_repr ⟨g, hg⟩).symm) ω
  have hprod : (fun ω ↦ f ω * star (g ω)) = ∑ p : Fin n × Fin n,
      (cf p.1 * star (cg p.2)) • (fun ω ↦ (b p.1 : Ω → 𝕜) ω * star ((b p.2 : Ω → 𝕜) ω)) := by
    ext ω
    rw [hf_eq ω, hg_eq ω, star_sum, Finset.sum_mul_sum, ← Finset.univ_product_univ,
      Finset.sum_product, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, star_mul']; ring
  exact hprod ▸ Submodule.sum_mem _ fun p _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

instance instFiniteDimensionalSesqProdSubspace {Ω 𝕜 : Type*} [RCLike 𝕜]
    (V : Submodule 𝕜 (Ω → 𝕜)) [FiniteDimensional 𝕜 V] :
    FiniteDimensional 𝕜 (sesqProdSubspace V) := by
  rw [sesqProdSubspace_eq_span_basis V (Module.finBasis 𝕜 V)]
  exact FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)

/-- For any finite-dimensional `𝕜`-subspace `V`, `dim_𝕜 V^{(2)} ≤ (dim_𝕜 V)^2`. -/
theorem finrank_sesqProdSubspace_le_sq {Ω 𝕜 : Type*} [RCLike 𝕜]
    (V : Submodule 𝕜 (Ω → 𝕜)) [FiniteDimensional 𝕜 V] :
    Module.finrank 𝕜 (sesqProdSubspace V) ≤ (Module.finrank 𝕜 V) ^ 2 := by
  let b := Module.finBasis 𝕜 V
  let gen : Fin (Module.finrank 𝕜 V) × Fin (Module.finrank 𝕜 V) → Ω → 𝕜 :=
    fun p ω ↦ (b p.1 : Ω → 𝕜) ω * star ((b p.2 : Ω → 𝕜) ω)
  rw [sesqProdSubspace_eq_span_basis V b]
  exact (finrank_range_le_card gen).trans_eq (by simp [sq])

private lemma card_upperTri_fin : ∀ n : ℕ,
    Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = Nat.choose (n + 1) 2
  | 0 => by simp
  | n + 1 => by
    let e : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2} ≃
        {p : Fin n × Fin n // p.1 ≤ p.2} ⊕ Fin (n + 1) :=
      { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦
          if hj : j = Fin.last n then Sum.inr i
          else Sum.inl ⟨(i.castPred (ne_of_lt (lt_of_le_of_lt hij
            (Fin.lt_last_iff_ne_last.mpr hj))), j.castPred hj), Fin.le_iff_val_le_val.mpr hij⟩
        invFun := fun
          | Sum.inl ⟨(i', j'), hij'⟩ =>
            ⟨(i'.castSucc, j'.castSucc), Fin.castSucc_le_castSucc_iff.mpr hij'⟩
          | Sum.inr i => ⟨(i, Fin.last n), Fin.le_last i⟩
        left_inv := fun ⟨⟨i, j⟩, _⟩ ↦ by by_cases hj : j = Fin.last n <;> simp [hj]
        right_inv := by rintro (⟨⟨_, j'⟩, _⟩ | _) <;> simp [Fin.castSucc_ne_last] }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, card_upperTri_fin n,
      Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right, add_comm]

/-- Over `ℝ`, `dim_ℝ V^{(2)} ≤ (dim_ℝ V + 1).choose 2`. -/
theorem finrank_sesqProdSubspace_real_le_choose {Ω : Type*}
    (V : Submodule ℝ (Ω → ℝ)) [FiniteDimensional ℝ V] :
    Module.finrank ℝ (sesqProdSubspace V) ≤ Nat.choose (Module.finrank ℝ V + 1) 2 := by
  let b := Module.finBasis ℝ V
  let gen : {p : Fin (Module.finrank ℝ V) × Fin (Module.finrank ℝ V) // p.1 ≤ p.2} → Ω → ℝ :=
    fun u ω ↦ (b u.1.1 : Ω → ℝ) ω * (b u.1.2 : Ω → ℝ) ω
  have hle : sesqProdSubspace V ≤ Submodule.span ℝ (Set.range gen) := by
    rw [sesqProdSubspace_eq_span_basis V b]; refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩; dsimp only
    rcases le_total i j with hij | hji
    · exact (show (fun ω ↦ (b i : Ω → ℝ) ω * star ((b j : Ω → ℝ) ω)) = gen ⟨(i, j), hij⟩ by
        ext ω; simp [gen]) ▸ Submodule.subset_span ⟨⟨(i, j), hij⟩, rfl⟩
    · exact (show (fun ω ↦ (b i : Ω → ℝ) ω * star ((b j : Ω → ℝ) ω)) = gen ⟨(j, i), hji⟩ by
        ext ω; simp [gen, mul_comm]) ▸ Submodule.subset_span ⟨⟨(j, i), hji⟩, rfl⟩
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range gen)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range gen)
  exact (Submodule.finrank_mono hle).trans
    ((finrank_range_le_card gen).trans_eq (card_upperTri_fin _))

/-- If every `f ∈ V` belongs to `L_2(μ)`, then every `h ∈ sesqProdSubspace V` is `μ`-integrable.
-/
theorem integrable_of_mem_sesqProdSubspace {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {μ : Measure Ω} {V : Submodule 𝕜 (Ω → 𝕜)} (hV : ∀ f ∈ V, MemLp f 2 μ) :
    ∀ h ∈ sesqProdSubspace V, Integrable h μ := by
  intro h hh; rw [sesqProdSubspace_def] at hh
  refine Submodule.span_induction ?_ (integrable_zero _ _ _)
    (fun _ _ _ _ h1 h2 ↦ h1.add h2) (fun c _ _ h1 ↦ h1.smul c) hh
  rintro _ ⟨f, hf, g, hg, rfl⟩
  exact (hV f hf).integrable_mul <| by
    simpa [Function.comp_def, RCLike.star_def] using
      (RCLike.conjCLE (K := 𝕜)).toContinuousLinearMap.comp_memLp' (hV g hg)

/-- **Exact inner-product discretization**: for any positive measure `μ` and any finite-dimensional
`𝕜`-subspace `V` of `L_2(Ω, μ; 𝕜)`, letting `N = dim_𝕜 V^{(2)}`, we have `N ≤ (dim_𝕜 V)^2` and
there exist `N` nodes `x : Fin N → Ω` and non-negative weights `w : Fin N → ℝ` such that
`∫ ω, f ω * star (g ω) ∂μ = ∑ j, (w j : 𝕜) * (f (x j) * star (g (x j)))` for all `f, g ∈ V`. -/
theorem exists_mz_inner_product {Ω : Type u} {𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (μ : Measure Ω) (V : Submodule 𝕜 (Ω → 𝕜)) [FiniteDimensional 𝕜 V]
    (hV : ∀ f ∈ V, MemLp f 2 μ) :
    let N := Module.finrank 𝕜 (sesqProdSubspace V)
    N ≤ (Module.finrank 𝕜 V) ^ 2 ∧
      ∃ (x : Fin N → Ω) (w : Fin N → ℝ),
        (∀ j, 0 ≤ w j) ∧
          ∀ f ∈ V, ∀ g ∈ V,
            ∫ ω, f ω * star (g ω) ∂μ =
              ∑ j : Fin N, (w j : 𝕜) * (f (x j) * star (g (x j))) := by
  refine ⟨finrank_sesqProdSubspace_le_sq V, ?_⟩
  let W := sesqProdSubspace V
  obtain ⟨x₀, w₀, hw₀, hq₀⟩ :=
    exists_tchakaloff_quadrature μ W (integrable_of_mem_sesqProdSubspace hV)
  have hN_eq : effDim W = Module.finrank 𝕜 W :=
    (effDim_eq_finrank_iff_conjSubspace_eq W).mpr (conjSubspace_sesqProdSubspace V)
  let e : Fin (Module.finrank 𝕜 W) ≃ Fin (effDim W) := finCongr hN_eq.symm
  refine ⟨x₀ ∘ e, w₀ ∘ e, fun j ↦ hw₀ (e j), fun f hf g hg ↦ ?_⟩
  rw [hq₀ (fun ω ↦ f ω * star (g ω)) (mul_star_mem_sesqProdSubspace hf hg)]
  exact (Equiv.sum_comp e fun i ↦ (w₀ i : 𝕜) * (f (x₀ i) * star (g (x₀ i)))).symm

/-- Real-case refinement of exact inner-product discretization with node bound
`N ≤ (dim_ℝ V + 1).choose 2`. -/
theorem exists_mz_inner_product_real {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) (V : Submodule ℝ (Ω → ℝ)) [FiniteDimensional ℝ V]
    (hV : ∀ f ∈ V, MemLp f 2 μ) :
    let N := Module.finrank ℝ (sesqProdSubspace V)
    N ≤ Nat.choose (Module.finrank ℝ V + 1) 2 ∧
      ∃ (x : Fin N → Ω) (w : Fin N → ℝ),
        (∀ j, 0 ≤ w j) ∧
          ∀ f ∈ V, ∀ g ∈ V,
            ∫ ω, f ω * g ω ∂μ = ∑ j : Fin N, w j * (f (x j) * g (x j)) := by
  obtain ⟨-, x, w, hw, hq⟩ := exists_mz_inner_product μ V hV
  exact ⟨finrank_sesqProdSubspace_real_le_choose V, x, w, hw, fun f hf g hg ↦ by
    simpa using hq f hf g hg⟩

private lemma mul_star_self_eq_norm_sq {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : 𝕜) := by
  push_cast; simpa [RCLike.star_def] using RCLike.mul_conj z

private lemma l2_norm_eq_of_mul_star_eq {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {μ : Measure Ω} {M : ℕ} {x : Fin M → Ω} {w : Fin M → ℝ} {f : Ω → 𝕜}
    (h : ∫ ω, f ω * star (f ω) ∂μ = ∑ j : Fin M, (w j : 𝕜) * (f (x j) * star (f (x j)))) :
    ∫ ω, ‖f ω‖ ^ 2 ∂μ = ∑ j : Fin M, w j * ‖f (x j)‖ ^ 2 := by
  simp_rw [mul_star_self_eq_norm_sq] at h
  rw [integral_ofReal, show (∑ j, (w j : 𝕜) * ((‖f (x j)‖ ^ 2 : ℝ) : 𝕜)) =
    ((∑ j, w j * ‖f (x j)‖ ^ 2 : ℝ) : 𝕜) by push_cast; rfl] at h
  exact RCLike.ofReal_inj.mp h

/-- **Exact `L_2`-Marcinkiewicz–Zygmund equality**: for any positive measure `μ` and any
finite-dimensional `𝕜`-subspace `V` of `L_2(Ω, μ; 𝕜)`, letting `N = dim_𝕜 V^{(2)}`, there exist
`N` nodes `x : Fin N → Ω` and non-negative weights `w : Fin N → ℝ` such that
`∫ ω, ‖f ω‖ ^ 2 ∂μ = ∑ j, w j * ‖f (x j)‖ ^ 2` for all `f ∈ V`. -/
theorem exists_exact_l2_mz {Ω : Type u} {𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (μ : Measure Ω) (V : Submodule 𝕜 (Ω → 𝕜)) [FiniteDimensional 𝕜 V]
    (hV : ∀ f ∈ V, MemLp f 2 μ) :
    let N := Module.finrank 𝕜 (sesqProdSubspace V)
    ∃ (x : Fin N → Ω) (w : Fin N → ℝ),
      (∀ j, 0 ≤ w j) ∧
        ∀ f ∈ V, ∫ ω, ‖f ω‖ ^ 2 ∂μ = ∑ j : Fin N, w j * ‖f (x j)‖ ^ 2 := by
  obtain ⟨-, x, w, hw, hq⟩ := exists_mz_inner_product μ V hV
  exact ⟨x, w, hw, fun f hf ↦ l2_norm_eq_of_mul_star_eq (hq f hf f hf)⟩

/-- Real-case exact `L_2`-Marcinkiewicz–Zygmund equality with `N ≤ (dim_ℝ V + 1).choose 2`. -/
theorem exists_exact_l2_mz_real {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) (V : Submodule ℝ (Ω → ℝ)) [FiniteDimensional ℝ V]
    (hV : ∀ f ∈ V, MemLp f 2 μ) :
    let N := Module.finrank ℝ (sesqProdSubspace V)
    N ≤ Nat.choose (Module.finrank ℝ V + 1) 2 ∧
      ∃ (x : Fin N → Ω) (w : Fin N → ℝ),
        (∀ j, 0 ≤ w j) ∧
          ∀ f ∈ V, ∫ ω, ‖f ω‖ ^ 2 ∂μ = ∑ j : Fin N, w j * ‖f (x j)‖ ^ 2 :=
  ⟨finrank_sesqProdSubspace_real_le_choose V, exists_exact_l2_mz μ V hV⟩

/-- **Polarization equivalence**: for any subspace `V` of `L_2(Ω, μ; 𝕜)` and any fixed nodes
`x : Fin M → Ω` and real weights `w : Fin M → ℝ`, exact sesquilinear inner-product quadrature on
`V × V` holds if and only if the exact `L_2`-Marcinkiewicz–Zygmund norm equality holds on `V`. -/
theorem mz_inner_product_iff_l2_norm {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (μ : Measure Ω) (V : Submodule 𝕜 (Ω → 𝕜)) (hV : ∀ f ∈ V, MemLp f 2 μ)
    {M : ℕ} (x : Fin M → Ω) (w : Fin M → ℝ) :
    (∀ f ∈ V, ∀ g ∈ V,
      ∫ ω, f ω * star (g ω) ∂μ = ∑ j : Fin M, (w j : 𝕜) * (f (x j) * star (g (x j)))) ↔
    (∀ f ∈ V, ∫ ω, ‖f ω‖ ^ 2 ∂μ = ∑ j : Fin M, w j * ‖f (x j)‖ ^ 2) := by
  refine ⟨fun hq f hf ↦ l2_norm_eq_of_mul_star_eq (hq f hf f hf), fun hl2 f hf g hg ↦ ?_⟩
  let W := sesqProdSubspace V
  let L : W →ₗ[𝕜] 𝕜 :=
    { toFun := fun u ↦ ∫ ω, (u : Ω → 𝕜) ω ∂μ - ∑ j : Fin M, (w j : 𝕜) * (u : Ω → 𝕜) (x j)
      map_add' := fun u v ↦ by
        change ∫ ω, (u : Ω → 𝕜) ω + (v : Ω → 𝕜) ω ∂μ - _ = _
        rw [integral_add (integrable_of_mem_sesqProdSubspace hV _ u.2)
          (integrable_of_mem_sesqProdSubspace hV _ v.2)]
        simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun c u ↦ by
        change ∫ ω, c • (u : Ω → 𝕜) ω ∂μ - _ = c * _
        rw [integral_smul, smul_eq_mul, mul_sub, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]; ring }
  have hdiag : ∀ (h : Ω → 𝕜) (hh : h ∈ V),
      L ⟨fun ω ↦ h ω * star (h ω), mul_star_mem_sesqProdSubspace hh hh⟩ = 0 := fun h hh ↦ by
    change (∫ ω, h ω * star (h ω) ∂μ) - ∑ j : Fin M, (w j : 𝕜) * (h (x j) * star (h (x j))) = 0
    simp_rw [mul_star_self_eq_norm_sq]; rw [integral_ofReal, hl2 h hh]; push_cast; ring
  suffices hzero : L ⟨fun ω ↦ f ω * star (g ω), mul_star_mem_sesqProdSubspace hf hg⟩ = 0 from
    sub_eq_zero.mp hzero
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI0 | hI1
  · have hstar_eq : ∀ z : 𝕜, star z = z := fun z ↦ by
      rw [RCLike.star_def]; exact RCLike.conj_eq_iff_im.mpr (RCLike.im_eq_zero hI0 z)
    have hpol : (4 : 𝕜) • (⟨fun ω ↦ f ω * star (g ω), mul_star_mem_sesqProdSubspace hf hg⟩ : W) =
        ⟨fun ω ↦ (f + g) ω * star ((f + g) ω),
          mul_star_mem_sesqProdSubspace (V.add_mem hf hg) (V.add_mem hf hg)⟩ -
        ⟨fun ω ↦ (f - g) ω * star ((f - g) ω),
          mul_star_mem_sesqProdSubspace (V.sub_mem hf hg) (V.sub_mem hf hg)⟩ := by
      apply Subtype.ext; ext ω
      simp only [SetLike.val_smul, Submodule.coe_sub, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
        smul_eq_mul, hstar_eq]; ring
    have hL := congrArg L hpol
    rw [map_smul, map_sub, hdiag _ (V.add_mem hf hg), hdiag _ (V.sub_mem hf hg), sub_zero,
      smul_eq_mul] at hL
    exact (mul_eq_zero.mp hL).resolve_left (by norm_num)
  · let I : 𝕜 := RCLike.I
    have hI_sq : I * I = -1 := RCLike.I_mul_I_of_ne_zero (fun h0 ↦ by simp [h0] at hI1)
    have hstar_I : star I = -I := by simp [I, RCLike.star_def]
    have hp1 := V.add_mem hf hg; have hm1 := V.sub_mem hf hg
    have hpI := V.add_mem hf (V.smul_mem I hg); have hmI := V.sub_mem hf (V.smul_mem I hg)
    have hpol : (4 : 𝕜) • (⟨fun ω ↦ f ω * star (g ω), mul_star_mem_sesqProdSubspace hf hg⟩ : W) =
        (⟨fun ω ↦ (f + g) ω * star ((f + g) ω), mul_star_mem_sesqProdSubspace hp1 hp1⟩ -
          ⟨fun ω ↦ (f - g) ω * star ((f - g) ω), mul_star_mem_sesqProdSubspace hm1 hm1⟩) +
        I • (⟨fun ω ↦ (f + I • g) ω * star ((f + I • g) ω),
              mul_star_mem_sesqProdSubspace hpI hpI⟩ -
            ⟨fun ω ↦ (f - I • g) ω * star ((f - I • g) ω),
              mul_star_mem_sesqProdSubspace hmI hmI⟩) := by
      apply Subtype.ext; ext ω
      simp only [SetLike.val_smul, Submodule.coe_add, Submodule.coe_sub, Pi.smul_apply,
        Pi.add_apply, Pi.sub_apply, smul_eq_mul, star_add, star_sub, star_mul', hstar_I]
      linear_combination (2 * f ω * star (g ω) - 2 * g ω * star (f ω)) * hI_sq
    have hL := congrArg L hpol
    rw [map_smul, map_add, map_sub, map_smul, map_sub, hdiag _ hp1, hdiag _ hm1, hdiag _ hpI,
      hdiag _ hmI] at hL
    simp only [sub_zero, smul_eq_mul, mul_zero, add_zero] at hL
    exact (mul_eq_zero.mp hL).resolve_left (by norm_num)

end SesqProdAndL2

/-! ### 3. Homogeneous Polynomial Space and Even-Exponent `L_p` Equalities -/

section EvenLpMZ

/-- Subspace `W_n` spanned by degree-`m` monomials `∏ j, φ j ^ (k j)` (`∑ j, k j = m`) in a
generating family `φ : Fin n → Ω → 𝕜`. -/
def homogPolySubspace {Ω 𝕜 : Type*} [CommSemiring 𝕜] {n : ℕ}
    (φ : Fin n → Ω → 𝕜) (m : ℕ) : Submodule 𝕜 (Ω → 𝕜) :=
  Submodule.span 𝕜
    {h : Ω → 𝕜 | ∃ k : Fin n → ℕ, (∑ j, k j = m) ∧ h = fun ω ↦ ∏ j, φ j ω ^ k j}

theorem homogPolySubspace_def {Ω 𝕜 : Type*} [CommSemiring 𝕜] {n : ℕ}
    (φ : Fin n → Ω → 𝕜) (m : ℕ) :
    homogPolySubspace φ m =
      Submodule.span 𝕜
        {h : Ω → 𝕜 | ∃ k : Fin n → ℕ, (∑ j, k j = m) ∧ h = fun ω ↦ ∏ j, φ j ω ^ k j} := by
  rw [homogPolySubspace]

theorem prod_pow_mem_homogPolySubspace {Ω 𝕜 : Type*} [CommSemiring 𝕜] {n m : ℕ}
    (φ : Fin n → Ω → 𝕜) {k : Fin n → ℕ} (hk : ∑ j, k j = m) :
    (fun ω ↦ ∏ j, φ j ω ^ k j) ∈ homogPolySubspace φ m := by
  rw [homogPolySubspace_def]
  exact Submodule.subset_span ⟨k, hk, rfl⟩

/-- Basis-free homogeneous degree-`m` product subspace `span_𝕜 {∏ r : Fin m, g r | ∀ r, g r ∈ V}`
of a `𝕜`-subspace `V` of `Ω → 𝕜`. -/
def homogSubspace {Ω 𝕜 : Type*} [CommSemiring 𝕜]
    (V : Submodule 𝕜 (Ω → 𝕜)) (m : ℕ) : Submodule 𝕜 (Ω → 𝕜) :=
  Submodule.span 𝕜
    {h : Ω → 𝕜 | ∃ g : Fin m → Ω → 𝕜, (∀ r, g r ∈ V) ∧ h = fun ω ↦ ∏ r, g r ω}

theorem homogSubspace_def {Ω 𝕜 : Type*} [CommSemiring 𝕜]
    (V : Submodule 𝕜 (Ω → 𝕜)) (m : ℕ) :
    homogSubspace V m =
      Submodule.span 𝕜
        {h : Ω → 𝕜 | ∃ g : Fin m → Ω → 𝕜, (∀ r, g r ∈ V) ∧ h = fun ω ↦ ∏ r, g r ω} := by
  rw [homogSubspace]

theorem pow_mem_homogSubspace {Ω 𝕜 : Type*} [CommSemiring 𝕜] {V : Submodule 𝕜 (Ω → 𝕜)}
    {f : Ω → 𝕜} (hf : f ∈ V) (m : ℕ) :
    (fun ω ↦ f ω ^ m) ∈ homogSubspace V m := by
  rw [homogSubspace_def]
  refine Submodule.subset_span ⟨fun _ ↦ f, fun _ ↦ hf, ?_⟩
  ext ω; simp

private lemma one_mem_homogPolySubspace {Ω 𝕜 : Type*} [CommSemiring 𝕜] {n : ℕ}
    (φ : Fin n → Ω → 𝕜) :
    (fun _ : Ω ↦ (1 : 𝕜)) ∈ homogPolySubspace φ 0 := by
  simpa using prod_pow_mem_homogPolySubspace φ (k := 0) (by simp)

private lemma span_range_le_homogPolySubspace_one {Ω 𝕜 : Type*} [CommSemiring 𝕜] {n : ℕ}
    (φ : Fin n → Ω → 𝕜) :
    Submodule.span 𝕜 (Set.range φ) ≤ homogPolySubspace φ 1 := by
  classical
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  let k : Fin n → ℕ := Pi.single i 1
  have hk : ∑ j, k j = 1 := by simp [k]
  have hprod : (fun ω ↦ ∏ j, φ j ω ^ k j) = φ i := by
    ext ω
    rw [Finset.prod_eq_single i]
    · simp [k]
    · intro j _ hji; simp [k, Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [← hprod]
  exact prod_pow_mem_homogPolySubspace φ hk

private lemma mul_mem_of_mem_span {Ω 𝕜 : Type*} [CommSemiring 𝕜]
    {S₁ S₂ : Set (Ω → 𝕜)} {W : Submodule 𝕜 (Ω → 𝕜)} {u v : Ω → 𝕜}
    (hu : u ∈ Submodule.span 𝕜 S₁) (hv : v ∈ Submodule.span 𝕜 S₂)
    (hgen : ∀ a ∈ S₁, ∀ b ∈ S₂, (fun ω ↦ a ω * b ω) ∈ W) :
    (fun ω ↦ u ω * v ω) ∈ W := by
  refine Submodule.span_induction (fun a ha ↦ ?_) (by convert W.zero_mem; simp)
    (fun a b _ _ ha hb ↦ by convert W.add_mem ha hb using 1; ext ω; simp [add_mul])
    (fun c a _ ha ↦ by convert W.smul_mem c ha using 1; ext ω; simp [smul_eq_mul, mul_assoc]) hu
  refine Submodule.span_induction (fun b hb ↦ hgen a ha b hb) (by convert W.zero_mem; simp)
    (fun x y _ _ hx hy ↦ by convert W.add_mem hx hy using 1; ext ω; simp [mul_add])
    (fun c x _ hx ↦ by convert W.smul_mem c hx using 1; ext ω; simp [smul_eq_mul]; ring) hv

private lemma mul_mem_homogPolySubspace_add {Ω 𝕜 : Type*} [CommSemiring 𝕜] {n m₁ m₂ : ℕ}
    {φ : Fin n → Ω → 𝕜} {u v : Ω → 𝕜}
    (hu : u ∈ homogPolySubspace φ m₁) (hv : v ∈ homogPolySubspace φ m₂) :
    (fun ω ↦ u ω * v ω) ∈ homogPolySubspace φ (m₁ + m₂) := by
  rw [homogPolySubspace_def] at hu hv
  refine mul_mem_of_mem_span hu hv ?_
  rintro _ ⟨k₁, rfl, rfl⟩ _ ⟨k₂, rfl, rfl⟩
  have hprod : (fun ω ↦ (∏ j, φ j ω ^ k₁ j) * ∏ j, φ j ω ^ k₂ j) =
      fun ω ↦ ∏ j, φ j ω ^ (k₁ j + k₂ j) := by
    ext ω; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ (pow_add (φ j ω) (k₁ j) (k₂ j)).symm
  exact hprod ▸ prod_pow_mem_homogPolySubspace φ (by rw [Finset.sum_add_distrib])

/-- Any `m`-th power of a function `f ∈ span_𝕜 (range φ)` belongs to `homogPolySubspace φ m`. -/
theorem pow_mem_homogPolySubspace {Ω 𝕜 : Type*} [CommSemiring 𝕜] {n : ℕ}
    {φ : Fin n → Ω → 𝕜} {f : Ω → 𝕜} (hf : f ∈ Submodule.span 𝕜 (Set.range φ)) :
    ∀ m : ℕ, (fun ω ↦ f ω ^ m) ∈ homogPolySubspace φ m
  | 0 => by convert one_mem_homogPolySubspace φ; simp
  | m + 1 => by
    convert mul_mem_homogPolySubspace_add (pow_mem_homogPolySubspace hf m)
      (span_range_le_homogPolySubspace_one φ hf) using 1
    ext ω; exact pow_succ (f ω) m

private lemma finset_prod_pow_mem_homogPolySubspace {Ω 𝕜 ι : Type*} [CommSemiring 𝕜] {n : ℕ}
    {φ : Fin n → Ω → 𝕜} {ψ : ι → Ω → 𝕜} (k : ι → ℕ) :
    ∀ (s : Finset ι), (∀ i ∈ s, ψ i ∈ Submodule.span 𝕜 (Set.range φ)) →
      (fun ω ↦ ∏ i ∈ s, ψ i ω ^ k i) ∈ homogPolySubspace φ (∑ i ∈ s, k i) := by
  classical
  intro s; refine Finset.induction_on s (fun _ ↦ by simpa using one_mem_homogPolySubspace φ) ?_
  intro i s his ih hmem
  rw [Finset.sum_insert his]
  convert mul_mem_homogPolySubspace_add
    (pow_mem_homogPolySubspace (hmem i (Finset.mem_insert_self i s)) (k i))
    (ih fun j hj ↦ hmem j (Finset.mem_insert_of_mem hj)) using 1
  ext ω; exact Finset.prod_insert his

/-- Monotonicity of `homogPolySubspace` in the linear span of the generating family. -/
theorem homogPolySubspace_le_of_span_le {Ω 𝕜 : Type*} [CommSemiring 𝕜] {n₁ n₂ : ℕ}
    {ψ : Fin n₁ → Ω → 𝕜} {φ : Fin n₂ → Ω → 𝕜}
    (hspan : Submodule.span 𝕜 (Set.range ψ) ≤ Submodule.span 𝕜 (Set.range φ)) (m : ℕ) :
    homogPolySubspace ψ m ≤ homogPolySubspace φ m := by
  rw [homogPolySubspace_def]
  exact Submodule.span_le.mpr fun _ ⟨k, hk, hh⟩ ↦ hh ▸ hk ▸
    finset_prod_pow_mem_homogPolySubspace k Finset.univ
      fun i _ ↦ hspan (Submodule.subset_span ⟨i, rfl⟩)

/-- **Basis invariance of `W_n`**: `homogPolySubspace φ m` depends only on `span_𝕜 (range φ)`. -/
theorem homogPolySubspace_eq_of_span_eq {Ω 𝕜 : Type*} [CommSemiring 𝕜] {n₁ n₂ : ℕ}
    {φ : Fin n₁ → Ω → 𝕜} {ψ : Fin n₂ → Ω → 𝕜}
    (hspan : Submodule.span 𝕜 (Set.range φ) = Submodule.span 𝕜 (Set.range ψ)) (m : ℕ) :
    homogPolySubspace φ m = homogPolySubspace ψ m :=
  le_antisymm (homogPolySubspace_le_of_span_le hspan.le m)
    (homogPolySubspace_le_of_span_le hspan.ge m)

private lemma mul_mem_homogSubspace_add {Ω 𝕜 : Type*} [CommSemiring 𝕜]
    {V : Submodule 𝕜 (Ω → 𝕜)} {m₁ m₂ : ℕ} {u v : Ω → 𝕜}
    (hu : u ∈ homogSubspace V m₁) (hv : v ∈ homogSubspace V m₂) :
    (fun ω ↦ u ω * v ω) ∈ homogSubspace V (m₁ + m₂) := by
  rw [homogSubspace_def] at hu hv ⊢
  refine mul_mem_of_mem_span hu hv ?_
  rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩
  refine Submodule.subset_span ⟨Fin.append g₁ g₂, fun r ↦ ?_, ?_⟩
  · exact Fin.addCases (fun i ↦ by rw [Fin.append_left]; exact hg₁ i)
      (fun j ↦ by rw [Fin.append_right]; exact hg₂ j) r
  · ext ω; symm; rw [Fin.prod_univ_add]
    congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_
    · rw [Fin.append_left]
    · rw [Fin.append_right]

/-- For any basis `b : Module.Basis (Fin n) 𝕜 V`, `homogPolySubspace` in the basis `b` coincides
with the basis-free subspace `homogSubspace V m`. -/
theorem homogPolySubspace_basis_eq_homogSubspace {Ω 𝕜 : Type*} [CommRing 𝕜]
    (V : Submodule 𝕜 (Ω → 𝕜)) {n : ℕ} (b : Module.Basis (Fin n) 𝕜 V) (m : ℕ) :
    homogPolySubspace (fun j ω ↦ (b j : Ω → 𝕜) ω) m = homogSubspace V m := by
  classical
  let φ : Fin n → Ω → 𝕜 := fun j ω ↦ (b j : Ω → 𝕜) ω
  have hspan_φ : V ≤ Submodule.span 𝕜 (Set.range φ) := fun f hf ↦ by
    have hr := congrArg Subtype.val (b.sum_repr ⟨f, hf⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul] at hr
    exact hr ▸ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  apply le_antisymm
  · rw [homogPolySubspace_def]
    refine Submodule.span_le.mpr fun _ ⟨k, hk, hh⟩ ↦ hh ▸ hk ▸ ?_
    have hrec : ∀ s : Finset (Fin n),
        (fun ω ↦ ∏ j ∈ s, φ j ω ^ k j) ∈ homogSubspace V (∑ j ∈ s, k j) := fun s ↦ by
      refine Finset.induction_on s (by simpa using pow_mem_homogSubspace V.zero_mem 0) ?_
      intro j s hjs ih; rw [Finset.sum_insert hjs]
      convert mul_mem_homogSubspace_add (pow_mem_homogSubspace (b j).2 (k j)) ih using 1
      ext ω; exact Finset.prod_insert hjs
    exact hrec Finset.univ
  · rw [homogSubspace_def]; refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, hg, rfl⟩
    have hg_span : Submodule.span 𝕜 (Set.range g) ≤ Submodule.span 𝕜 (Set.range φ) :=
      Submodule.span_le.mpr fun _ ⟨r, hr⟩ ↦ hr ▸ hspan_φ (hg r)
    refine homogPolySubspace_le_of_span_le hg_span m ?_
    simpa using prod_pow_mem_homogPolySubspace g (k := fun _ ↦ 1) (by simp)

private abbrev WeakComp (n m : ℕ) : Type :=
  {k : Fin n → Fin (m + 1) // ∑ j, (k j : ℕ) = m}

private lemma card_weakComp : ∀ n m : ℕ,
    Fintype.card (WeakComp n m) = Nat.choose (n + m - 1) m
  | 0, 0 => by
    rw [Nat.choose_zero_right, Fintype.card_eq_one_iff]
    exact ⟨⟨Fin.elim0, by simp⟩, fun ⟨_, _⟩ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  | 0, m + 1 => by
    have : IsEmpty (WeakComp 0 (m + 1)) := ⟨fun ⟨_, hk⟩ ↦ by simp at hk⟩
    rw [Fintype.card_eq_zero, Nat.choose_eq_zero_of_lt (by omega)]
  | n + 1, 0 => by
    rw [Nat.choose_zero_right, Fintype.card_eq_one_iff]
    refine ⟨⟨0, by simp⟩, fun ⟨k, hk⟩ ↦ Subtype.ext (funext fun j ↦ Fin.ext ?_)⟩
    exact (Finset.sum_eq_zero_iff.mp hk) j (Finset.mem_univ j)
  | n + 1, m + 1 => by
    let e : WeakComp (n + 1) (m + 1) ≃ WeakComp n (m + 1) ⊕ WeakComp (n + 1) m :=
      { toFun := fun ⟨k, hk⟩ ↦
          if h0 : (k 0 : ℕ) = 0 then
            Sum.inl ⟨fun j ↦ k j.succ, by rw [Fin.sum_univ_succ, h0, zero_add] at hk; exact hk⟩
          else
            Sum.inr ⟨fun j ↦
              if hj : j = 0 then
                ⟨(k 0 : ℕ) - 1, by
                  have := Finset.single_le_sum (f := fun i : Fin (n + 1) ↦ (k i : ℕ))
                    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
                  omega⟩
              else
                ⟨(k j : ℕ), by
                  obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj
                  have : (k 0 : ℕ) + (k j'.succ : ℕ) ≤ ∑ i : Fin (n + 1), (k i : ℕ) := by
                    rw [Fin.sum_univ_succ]
                    exact Nat.add_le_add_left (Finset.single_le_sum
                      (f := fun i : Fin n ↦ (k i.succ : ℕ)) (fun _ _ ↦ Nat.zero_le _)
                      (Finset.mem_univ j')) _
                  omega⟩,
              by rw [Fin.sum_univ_succ] at hk ⊢; simp only [↓reduceDIte, Fin.succ_ne_zero]; omega⟩
        invFun := fun
          | Sum.inl ⟨k', hk'⟩ => ⟨Fin.cons 0 k', by rw [Fin.sum_univ_succ]; simpa using hk'⟩
          | Sum.inr ⟨k', hk'⟩ =>
            ⟨fun j ↦ if j = 0 then ⟨(k' 0 : ℕ) + 1, Nat.succ_lt_succ (k' 0).2⟩
              else ⟨(k' j : ℕ), Nat.lt_succ_of_lt (k' j).2⟩,
             by rw [Fin.sum_univ_succ] at hk' ⊢; simp only [↓reduceIte, Fin.succ_ne_zero]; omega⟩
        left_inv := fun ⟨k, _⟩ ↦ by
          by_cases h0 : (k 0 : ℕ) = 0
          · simp only [h0, ↓reduceDIte]; apply Subtype.ext; ext j
            exact Fin.cases (by simpa using h0.symm) (fun _ ↦ rfl) j
          · simp only [h0, ↓reduceDIte]; apply Subtype.ext; ext j
            by_cases hj : j = 0
            · subst hj; simp; omega
            · simp [hj]
        right_inv := by
          rintro (⟨k', _⟩ | ⟨k', _⟩)
          · simp
          · simp only [↓reduceIte, Nat.succ_ne_zero _, ↓reduceDIte]
            congr 1; apply Subtype.ext; ext j
            by_cases hj : j = 0 <;> [subst hj; skip] <;> simp [*] }
    rw [Fintype.card_congr e, Fintype.card_sum, card_weakComp n (m + 1), card_weakComp (n + 1) m,
      show n + (m + 1) - 1 = n + m by omega, show (n + 1) + m - 1 = n + m by omega,
      show (n + 1) + (m + 1) - 1 = n + m + 1 by omega, Nat.choose_succ_succ, add_comm]

private lemma homogPolySubspace_eq_span_weakComp {Ω 𝕜 : Type*} [CommSemiring 𝕜] {n : ℕ}
    (φ : Fin n → Ω → 𝕜) (m : ℕ) :
    homogPolySubspace φ m =
      Submodule.span 𝕜 (Set.range fun c : WeakComp n m ↦ fun ω ↦ ∏ j, φ j ω ^ (c.1 j : ℕ)) := by
  rw [homogPolySubspace_def]; congr 1; ext h; simp only [Set.mem_ofPred_eq, Set.mem_range]
  exact ⟨fun ⟨k, hk, hh⟩ ↦ ⟨⟨fun j ↦ ⟨k j, Nat.lt_succ_of_le ((Finset.single_le_sum
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans_eq hk)⟩, hk⟩, hh.symm⟩,
    fun ⟨c, hh⟩ ↦ ⟨fun j ↦ (c.1 j : ℕ), c.2, hh.symm⟩⟩

instance instFiniteDimensionalHomogPolySubspace {Ω 𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (φ : Fin n → Ω → 𝕜) (m : ℕ) :
    FiniteDimensional 𝕜 (homogPolySubspace φ m) := by
  rw [homogPolySubspace_eq_span_weakComp φ m]
  exact FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)

instance instFiniteDimensionalHomogSubspace {Ω 𝕜 : Type*} [Field 𝕜]
    (V : Submodule 𝕜 (Ω → 𝕜)) [FiniteDimensional 𝕜 V] (m : ℕ) :
    FiniteDimensional 𝕜 (homogSubspace V m) := by
  rw [← homogPolySubspace_basis_eq_homogSubspace V (Module.finBasis 𝕜 V) m]; infer_instance

/-- **Weak-composition dimension bound**: `dim_𝕜 (homogPolySubspace φ m) ≤ (n + m - 1).choose m`.
-/
theorem finrank_homogPolySubspace_le {Ω 𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (φ : Fin n → Ω → 𝕜) (m : ℕ) :
    Module.finrank 𝕜 (homogPolySubspace φ m) ≤ Nat.choose (n + m - 1) m := by
  let gen : WeakComp n m → Ω → 𝕜 := fun c ω ↦ ∏ j, φ j ω ^ (c.1 j : ℕ)
  rw [homogPolySubspace_eq_span_weakComp φ m]
  exact (finrank_range_le_card gen).trans_eq (card_weakComp n m)

private lemma exists_split_weakComposition :
    ∀ {n : ℕ} (k : Fin n → ℕ) (m₁ m₂ : ℕ), (∑ j, k j = m₁ + m₂) →
      ∃ a b : Fin n → ℕ, (∑ j, a j = m₁) ∧ (∑ j, b j = m₂) ∧ k = a + b
  | 0, _, m₁, m₂, hk => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hk
    exact ⟨0, 0, by simp; omega, by simp; omega, Subsingleton.elim _ _⟩
  | n + 1, k, m₁, m₂, hk => by
    rw [Fin.sum_univ_succ] at hk
    let a₀ := min (k 0) m₁; let b₀ := k 0 - a₀
    obtain ⟨a', b', ha', hb', hab'⟩ := exists_split_weakComposition (fun i ↦ k i.succ)
      (m₁ - a₀) (m₂ - b₀) (by dsimp [a₀, b₀]; omega)
    refine ⟨Fin.cons a₀ a', Fin.cons b₀ b', ?_, ?_, funext fun j ↦ Fin.cases ?_ ?_ j⟩
    · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, ha']; dsimp [a₀]; omega
    · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, hb']; dsimp [a₀, b₀]; omega
    · simp only [Fin.cons_zero, Pi.add_apply]; dsimp [a₀, b₀]; omega
    · exact fun i ↦ by simpa using congr_fun hab' i

/-- Over `ℝ`, the sesquilinear product space of `homogPolySubspace φ m` equals
`homogPolySubspace φ (2 * m)`. -/
theorem sesqProdSubspace_homogPolySubspace_real_eq {Ω : Type*} {n : ℕ}
    (φ : Fin n → Ω → ℝ) (m : ℕ) :
    sesqProdSubspace (homogPolySubspace φ m) = homogPolySubspace φ (2 * m) := by
  apply le_antisymm
  · rw [sesqProdSubspace_def]; refine Submodule.span_le.mpr ?_
    rintro _ ⟨f, hf, g, hg, rfl⟩
    rw [show (fun ω ↦ f ω * star (g ω)) = fun ω ↦ f ω * g ω by ext ω; simp,
      show 2 * m = m + m by omega]
    exact mul_mem_homogPolySubspace_add hf hg
  · rw [homogPolySubspace_def]; refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_split_weakComposition k m m (by simpa [two_mul] using hk)
    rw [show (fun ω ↦ ∏ j, φ j ω ^ (a + b) j) =
      fun ω ↦ (∏ j, φ j ω ^ a j) * star (∏ j, φ j ω ^ b j) by
      ext ω; simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, star_trivial]]
    exact mul_star_mem_sesqProdSubspace
      (prod_pow_mem_homogPolySubspace φ ha) (prod_pow_mem_homogPolySubspace φ hb)

/-- **Integrability in `L_2` of `W_n`**: if `1 ≤ m` and every `φ j` belongs to `L_{2m}(μ)`, then
every `h ∈ homogPolySubspace φ m` belongs to `L_2(μ)`. -/
theorem memLp_two_of_mem_homogPolySubspace {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {μ : Measure Ω} {n m : ℕ} (hm : 1 ≤ m) {φ : Fin n → Ω → 𝕜}
    (hφ : ∀ j, MemLp (φ j) ((2 * m : ℕ) : ℝ≥0∞) μ) :
    ∀ h ∈ homogPolySubspace φ m, MemLp h 2 μ := by
  intro h hh; rw [homogPolySubspace_def] at hh
  refine Submodule.span_induction ?_ (MemLp.zero : MemLp (0 : Ω → 𝕜) 2 μ)
    (fun _ _ _ _ h1 h2 ↦ h1.add h2) (fun c _ _ h1 ↦ h1.const_smul c) hh
  rintro _ ⟨k, hk, rfl⟩
  classical
  have hmeas_prod : ∀ s : Finset (Fin n),
      AEStronglyMeasurable (fun ω ↦ ∏ j ∈ s, φ j ω ^ k j) μ := fun s ↦ by
    refine Finset.induction_on s aestronglyMeasurable_const fun j s hjs ih ↦ ?_
    simpa only [Finset.prod_insert hjs, Pi.mul_def] using
      ((continuous_pow (k j)).comp_aestronglyMeasurable (hφ j).aestronglyMeasurable).mul ih
  have hmeas := hmeas_prod Finset.univ
  let s : Finset (Fin n) := Finset.univ.filter fun j ↦ k j ≠ 0
  let w : Fin n → ℝ := fun j ↦ (k j : ℝ) / (m : ℝ)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hw_sum : ∑ j ∈ s, w j = 1 := by
    have hsub : ∑ j ∈ s, k j = ∑ j : Fin n, k j :=
      Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ by
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj; exact hj
    have hsum_k : ∑ j ∈ s, (k j : ℝ) = m := by exact_mod_cast hsub.trans hk
    dsimp [w]; rw [← Finset.sum_div, hsum_k, div_self hm_pos.ne']
  have hdom_int : Integrable (fun ω ↦ ∑ j ∈ s, w j * ‖φ j ω‖ ^ (2 * m)) μ :=
    integrable_finsetSum s fun j _ ↦ by
      have hint := (hφ j).integrable_norm_rpow (by positivity) (ENNReal.natCast_ne_top (2 * m))
      rw [ENNReal.toReal_natCast] at hint
      exact (show Integrable (fun ω ↦ ‖φ j ω‖ ^ (2 * m)) μ by
        simpa only [Real.rpow_natCast] using hint).const_mul (w j)
  rw [← integrable_norm_rpow_iff hmeas two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat]
  refine hdom_int.mono'
    (by simp_rw [Real.rpow_two]; exact (continuous_pow 2).comp_aestronglyMeasurable hmeas.norm)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.rpow_two, norm_prod,
    ← Finset.prod_pow]
  have hprod_s : (∏ j : Fin n, ‖φ j ω ^ k j‖ ^ 2) =
      ∏ j ∈ s, (‖φ j ω‖ ^ (2 * m)) ^ w j := by
    have hsub_prod : ∏ j ∈ s, ‖φ j ω ^ k j‖ ^ 2 = ∏ j : Fin n, ‖φ j ω ^ k j‖ ^ 2 :=
      Finset.prod_subset (Finset.filter_subset _ _) fun j _ hj ↦ by
        have hkj : k j = 0 := by simpa [s] using hj
        rw [hkj, pow_zero, norm_one, one_pow]
    rw [← hsub_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [norm_pow, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_natCast ‖φ j ω‖ (2 * m),
      ← Real.rpow_mul (norm_nonneg _)]
    congr 1; dsimp [w]; push_cast; field_simp [hm_pos.ne']
  rw [hprod_s]
  exact Real.geom_mean_le_arith_mean_weighted s w (fun j ↦ ‖φ j ω‖ ^ (2 * m))
    (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) hm_pos.le) hw_sum
    (fun _ _ ↦ pow_nonneg (norm_nonneg _) _)

private lemma memLp_two_of_mem_homogSubspace {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {μ : Measure Ω} {m : ℕ} (hm : 1 ≤ m) (V : Submodule 𝕜 (Ω → 𝕜)) [FiniteDimensional 𝕜 V]
    (hV : ∀ f ∈ V, MemLp f ((2 * m : ℕ) : ℝ≥0∞) μ) :
    ∀ g ∈ homogSubspace V m, MemLp g 2 μ := by
  let b := Module.finBasis 𝕜 V
  rw [← homogPolySubspace_basis_eq_homogSubspace V b m]
  exact memLp_two_of_mem_homogPolySubspace hm fun j ↦ hV _ (b j).2

/-- **Exact `L_p`-Marcinkiewicz–Zygmund equality for even `p ∈ 2ℕ`**: for any positive measure
`μ`, even integer `p ≥ 2`, and finite-dimensional `𝕜`-subspace `V` of `L_p(Ω, μ; 𝕜)`, letting
`W = homogSubspace V (p / 2)` and `N = dim_𝕜 W^{(2)}`, we have
`N ≤ ((dim_𝕜 V + p / 2 - 1).choose (p / 2))^2` and there exist `N` nodes `x : Fin N → Ω` and
non-negative weights `w : Fin N → ℝ` such that
`∫ ω, ‖f ω‖ ^ p ∂μ = ∑ j, w j * ‖f (x j)‖ ^ p` for all `f ∈ V`. -/
theorem exists_even_lp_mz {Ω : Type u} {𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (μ : Measure Ω) {p : ℕ} (hp_even : Even p) (hp_ge : 2 ≤ p)
    (V : Submodule 𝕜 (Ω → 𝕜)) [FiniteDimensional 𝕜 V]
    (hV : ∀ f ∈ V, MemLp f (p : ℝ≥0∞) μ) :
    let W := homogSubspace V (p / 2)
    let N := Module.finrank 𝕜 (sesqProdSubspace W)
    N ≤ (Nat.choose (Module.finrank 𝕜 V + p / 2 - 1) (p / 2)) ^ 2 ∧
      ∃ (x : Fin N → Ω) (w : Fin N → ℝ),
        (∀ j, 0 ≤ w j) ∧
          ∀ f ∈ V, ∫ ω, ‖f ω‖ ^ p ∂μ = ∑ j : Fin N, w j * ‖f (x j)‖ ^ p := by
  let m := p / 2
  have hm_ge : 1 ≤ m := by dsimp [m]; omega
  have hp_eq : 2 * m = p := by rcases hp_even with ⟨k, rfl⟩; dsimp [m]; omega
  let b := Module.finBasis 𝕜 V
  let φ : Fin (Module.finrank 𝕜 V) → Ω → 𝕜 := fun j ω ↦ (b j : Ω → 𝕜) ω
  have hW_l2 : ∀ g ∈ homogSubspace V m, MemLp g 2 μ :=
    memLp_two_of_mem_homogSubspace hm_ge V fun f hf ↦ by simpa only [hp_eq] using hV f hf
  have hdim_N : Module.finrank 𝕜 (sesqProdSubspace (homogSubspace V m)) ≤
      (Nat.choose (Module.finrank 𝕜 V + m - 1) m) ^ 2 :=
    (finrank_sesqProdSubspace_le_sq _).trans <| by
      rw [← homogPolySubspace_basis_eq_homogSubspace V b m]
      exact Nat.pow_le_pow_left (finrank_homogPolySubspace_le φ m) 2
  obtain ⟨x, w, hw, hq⟩ := exists_exact_l2_mz μ (homogSubspace V m) hW_l2
  refine ⟨hdim_N, x, w, hw, fun f hf ↦ ?_⟩
  have hnorm_pow : ∀ z : 𝕜, ‖z ^ m‖ ^ 2 = ‖z‖ ^ p := fun z ↦ by
    rw [norm_pow, ← pow_mul, mul_comm, hp_eq]
  simpa only [hnorm_pow] using hq (fun ω ↦ f ω ^ m) (pow_mem_homogSubspace hf m)

/-- Basis-indexed formulation of the even-exponent `L_p`-Marcinkiewicz–Zygmund theorem directly
on `W = homogPolySubspace (fun j ω ↦ (b j : Ω → 𝕜) ω) (p / 2)`. -/
theorem exists_even_lp_mz_of_basis {Ω : Type u} {𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (μ : Measure Ω) {p n : ℕ} (hp_even : Even p) (hp_ge : 2 ≤ p)
    (V : Submodule 𝕜 (Ω → 𝕜)) (b : Module.Basis (Fin n) 𝕜 V)
    (hV : ∀ f ∈ V, MemLp f (p : ℝ≥0∞) μ) :
    let W := homogPolySubspace (fun j ω ↦ (b j : Ω → 𝕜) ω) (p / 2)
    let N := Module.finrank 𝕜 (sesqProdSubspace W)
    N ≤ (Nat.choose (n + p / 2 - 1) (p / 2)) ^ 2 ∧
      ∃ (x : Fin N → Ω) (w : Fin N → ℝ),
        (∀ j, 0 ≤ w j) ∧
          ∀ f ∈ V, ∫ ω, ‖f ω‖ ^ p ∂μ = ∑ j : Fin N, w j * ‖f (x j)‖ ^ p := by
  have : FiniteDimensional 𝕜 V := Module.Finite.of_basis b
  have hn : Module.finrank 𝕜 V = n := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hW_eq := homogPolySubspace_basis_eq_homogSubspace V b (p / 2)
  obtain ⟨hdim, x, w, hw, hq⟩ := exists_even_lp_mz μ hp_even hp_ge V hV
  let e : Fin (Module.finrank 𝕜 (sesqProdSubspace (homogPolySubspace
      (fun j ω ↦ (b j : Ω → 𝕜) ω) (p / 2)))) ≃
      Fin (Module.finrank 𝕜 (sesqProdSubspace (homogSubspace V (p / 2)))) :=
    finCongr (by rw [hW_eq])
  exact ⟨by rw [hW_eq, ← hn]; exact hdim, x ∘ e, w ∘ e, fun j ↦ hw (e j), fun f hf ↦
    (hq f hf).trans (Equiv.sum_comp e fun i ↦ w i * ‖f (x i)‖ ^ p).symm⟩

/-- Real-case refinement of the even-exponent `L_p`-Marcinkiewicz–Zygmund theorem with node bound
`N ≤ (dim_ℝ V + p - 1).choose p`. -/
theorem exists_even_lp_mz_real {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) {p : ℕ} (hp_even : Even p) (hp_ge : 2 ≤ p)
    (V : Submodule ℝ (Ω → ℝ)) [FiniteDimensional ℝ V]
    (hV : ∀ f ∈ V, MemLp f (p : ℝ≥0∞) μ) :
    let W := homogSubspace V (p / 2)
    let N := Module.finrank ℝ (sesqProdSubspace W)
    N ≤ Nat.choose (Module.finrank ℝ V + p - 1) p ∧
      ∃ (x : Fin N → Ω) (w : Fin N → ℝ),
        (∀ j, 0 ≤ w j) ∧
          ∀ f ∈ V, ∫ ω, ‖f ω‖ ^ p ∂μ = ∑ j : Fin N, w j * ‖f (x j)‖ ^ p := by
  obtain ⟨-, x, w, hw, hq⟩ := exists_even_lp_mz μ hp_even hp_ge V hV
  let m := p / 2
  have hp_eq : 2 * m = p := by rcases hp_even with ⟨k, rfl⟩; dsimp [m]; omega
  let b := Module.finBasis ℝ V
  let φ : Fin (Module.finrank ℝ V) → Ω → ℝ := fun j ω ↦ (b j : Ω → ℝ) ω
  refine ⟨?_, x, w, hw, hq⟩
  rw [← homogPolySubspace_basis_eq_homogSubspace V b m,
    sesqProdSubspace_homogPolySubspace_real_eq φ m, hp_eq]
  exact finrank_homogPolySubspace_le φ p

end EvenLpMZ

/-! ### 4. Finite-Measure Normalization and Minimal Node Count -/

section Remarks

/-- Finite-measure `(N + 1)`-node exact inner-product discretization with weight sum `μ(Ω)`. -/
theorem exists_mz_inner_product_sum_eq {Ω : Type u} {𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (μ : Measure Ω) [IsFiniteMeasure μ] [Nonempty Ω]
    (V : Submodule 𝕜 (Ω → 𝕜)) [FiniteDimensional 𝕜 V]
    (hV : ∀ f ∈ V, MemLp f 2 μ) :
    let N := Module.finrank 𝕜 (sesqProdSubspace V)
    ∃ (x : Fin (N + 1) → Ω) (w : Fin (N + 1) → ℝ),
      (∀ j, 0 ≤ w j) ∧ ∑ j : Fin (N + 1), w j = μ.real Set.univ ∧
        ∀ f ∈ V, ∀ g ∈ V,
          ∫ ω, f ω * star (g ω) ∂μ =
            ∑ j : Fin (N + 1), (w j : 𝕜) * (f (x j) * star (g (x j))) := by
  let W := sesqProdSubspace V
  obtain ⟨x₀, w₀, hw₀, hsum₀, hq₀⟩ :=
    exists_tchakaloff_quadrature_sum_eq μ W (integrable_of_mem_sesqProdSubspace hV)
  have hN_eq : effDim W = Module.finrank 𝕜 W :=
    (effDim_eq_finrank_iff_conjSubspace_eq W).mpr (conjSubspace_sesqProdSubspace V)
  let e : Fin (Module.finrank 𝕜 W + 1) ≃ Fin (effDim W + 1) :=
    finCongr (congrArg (· + 1) hN_eq.symm)
  refine ⟨x₀ ∘ e, w₀ ∘ e, fun j ↦ hw₀ (e j), hsum₀ ▸ Equiv.sum_comp e w₀, fun f hf g hg ↦ ?_⟩
  rw [hq₀ (fun ω ↦ f ω * star (g ω)) (mul_star_mem_sesqProdSubspace hf hg)]
  exact (Equiv.sum_comp e fun i ↦ (w₀ i : 𝕜) * (f (x₀ i) * star (g (x₀ i)))).symm

/-- Finite-measure `(N + 1)`-node exact `L_2`-Marcinkiewicz–Zygmund equality with weight sum
`μ(Ω)`. -/
theorem exists_exact_l2_mz_sum_eq {Ω : Type u} {𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (μ : Measure Ω) [IsFiniteMeasure μ] [Nonempty Ω]
    (V : Submodule 𝕜 (Ω → 𝕜)) [FiniteDimensional 𝕜 V]
    (hV : ∀ f ∈ V, MemLp f 2 μ) :
    let N := Module.finrank 𝕜 (sesqProdSubspace V)
    ∃ (x : Fin (N + 1) → Ω) (w : Fin (N + 1) → ℝ),
      (∀ j, 0 ≤ w j) ∧ ∑ j : Fin (N + 1), w j = μ.real Set.univ ∧
        ∀ f ∈ V, ∫ ω, ‖f ω‖ ^ 2 ∂μ = ∑ j : Fin (N + 1), w j * ‖f (x j)‖ ^ 2 := by
  obtain ⟨x, w, hw, hsum, hq⟩ := exists_mz_inner_product_sum_eq μ V hV
  exact ⟨x, w, hw, hsum, fun f hf ↦ l2_norm_eq_of_mul_star_eq (hq f hf f hf)⟩

/-- Finite-measure `(N + 1)`-node exact even-`p` `L_p`-Marcinkiewicz–Zygmund equality with weight
sum `μ(Ω)`. -/
theorem exists_even_lp_mz_sum_eq {Ω : Type u} {𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (μ : Measure Ω) [IsFiniteMeasure μ] [Nonempty Ω]
    {p : ℕ} (hp_even : Even p) (hp_ge : 2 ≤ p)
    (V : Submodule 𝕜 (Ω → 𝕜)) [FiniteDimensional 𝕜 V]
    (hV : ∀ f ∈ V, MemLp f (p : ℝ≥0∞) μ) :
    let W := homogSubspace V (p / 2)
    let N := Module.finrank 𝕜 (sesqProdSubspace W)
    ∃ (x : Fin (N + 1) → Ω) (w : Fin (N + 1) → ℝ),
      (∀ j, 0 ≤ w j) ∧ ∑ j : Fin (N + 1), w j = μ.real Set.univ ∧
        ∀ f ∈ V, ∫ ω, ‖f ω‖ ^ p ∂μ = ∑ j : Fin (N + 1), w j * ‖f (x j)‖ ^ p := by
  let m := p / 2
  have hm_ge : 1 ≤ m := by dsimp [m]; omega
  have hp_eq : 2 * m = p := by rcases hp_even with ⟨k, rfl⟩; dsimp [m]; omega
  obtain ⟨x, w, hw, hsum, hq⟩ := exists_exact_l2_mz_sum_eq μ (homogSubspace V m)
    (memLp_two_of_mem_homogSubspace hm_ge V fun f hf ↦ by simpa only [hp_eq] using hV f hf)
  refine ⟨x, w, hw, hsum, fun f hf ↦ ?_⟩
  have hnorm_pow : ∀ z : 𝕜, ‖z ^ m‖ ^ 2 = ‖z‖ ^ p := fun z ↦ by
    rw [norm_pow, ← pow_mul, mul_comm, hp_eq]
  simpa only [hnorm_pow] using hq (fun ω ↦ f ω ^ m) (pow_mem_homogSubspace hf m)

/-- **Lower bound on `L_p`-Marcinkiewicz–Zygmund node count**: for `1 ≤ p < ∞`, if a subspace `V`
of `L_p(Ω, μ; 𝕜)` embeds injectively modulo `μ`-null sets (`∀ f ∈ V, f =ᵐ[μ] 0 → f = 0`), then
every `k`-node `L_p`-Marcinkiewicz–Zygmund equality on `V` satisfies `dim_𝕜 V ≤ k`. -/
theorem mz_min_nodes_ge_finrank {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (μ : Measure Ω) {p : ℝ} (hp : 1 ≤ p)
    (V : Submodule 𝕜 (Ω → 𝕜))
    (hV : ∀ f ∈ V, MemLp f (ENNReal.ofReal p) μ)
    (hinj : ∀ f ∈ V, f =ᵐ[μ] 0 → f = 0)
    {k : ℕ} (x : Fin k → Ω) (w : Fin k → ℝ)
    (hq : ∀ f ∈ V, ∫ ω, ‖f ω‖ ^ p ∂μ = ∑ j : Fin k, w j * ‖f (x j)‖ ^ p) :
    Module.finrank 𝕜 V ≤ k := by
  let ev : V →ₗ[𝕜] (Fin k → 𝕜) :=
    { toFun := fun f j ↦ (f : Ω → 𝕜) (x j), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hev_inj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨f, hf⟩ hker
    have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
    have hrhs : ∑ j : Fin k, w j * ‖f (x j)‖ ^ p = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hfx : f (x j) = 0 := congr_fun (LinearMap.mem_ker.mp hker) j
        rw [hfx, norm_zero, Real.zero_rpow hp_pos.ne', mul_zero]
    have hint_f : Integrable (fun ω ↦ ‖f ω‖ ^ p) μ := by
      simpa [ENNReal.toReal_ofReal hp_pos.le] using
        (hV f hf).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    have hae_rpow := (integral_eq_zero_iff_of_nonneg
      (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hint_f).mp ((hq f hf).trans hrhs)
    refine Subtype.ext (hinj f hf ?_)
    filter_upwards [hae_rpow] with ω hω
    by_contra hne
    exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) p).ne' hω
  simpa using LinearMap.finrank_le_finrank_of_injective hev_inj

private lemma nOptSubspace_diag_eq_span (n : ℕ) :
    nOptSubspace n n = Submodule.span ℝ (Set.range fun j : Fin n ↦ nOptPhi j.1) := by
  rw [nOptSubspace_def]; congr 1; ext f
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨_, hnk, hkn, _⟩)
    · exact ⟨⟨j, hj⟩, rfl⟩
    · omega
  · rintro ⟨j, rfl⟩; exact Or.inl ⟨j.1, j.2, rfl⟩

private lemma nOptPhi_disjoint_eval {i j : ℕ} (hij : i ≠ j) {x : ℝ}
    (hx : x ∈ Set.Ioo (i : ℝ) (i + 1)) :
    nOptPhi j x = 0 := by
  have hxnot : x ∉ Set.Ioo (j : ℝ) (j + 1) := fun hmem ↦ by
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith [hx.2, hmem.1]
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith [hx.1, hmem.2]
  simp [nOptPhi_apply, hxnot]

/-- **Sharpness of the `dim_𝕜 V` lower bound**: for every `n : ℕ` and `1 ≤ p < ∞`, the step
subspace `nOptSubspace n n` on `ℝ` has dimension `n`, consists of `L_p(ℝ)` functions embedding
injectively modulo Lebesgue null sets, and admits an exact `n`-node `L_p`-Marcinkiewicz–Zygmund
equality with nodes `x j = j + 1 / 2` and weights `w j = 1` (hence `n` is the minimal node count).
-/
theorem nOptSubspace_exact_lp_mz (n : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    Module.finrank ℝ (nOptSubspace n n) = n ∧
      (∀ f ∈ nOptSubspace n n, MemLp f (ENNReal.ofReal p) volume) ∧
      (∀ f ∈ nOptSubspace n n, f =ᵐ[volume] 0 → f = 0) ∧
      (∀ f ∈ nOptSubspace n n,
        ∫ t : ℝ, ‖f t‖ ^ p = ∑ j : Fin n, (1 : ℝ) * ‖f ((j.1 : ℝ) + 1 / 2)‖ ^ p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hmemLp : ∀ f ∈ nOptSubspace n n, MemLp f (ENNReal.ofReal p) volume := fun f hf ↦ by
    rw [nOptSubspace_diag_eq_span] at hf
    refine Submodule.span_induction ?_ (MemLp.zero : MemLp (0 : ℝ → ℝ) (ENNReal.ofReal p) volume)
      (fun _ _ _ _ h1 h2 ↦ h1.add h2) (fun c _ _ h1 ↦ h1.const_smul c) hf
    rintro _ ⟨j, rfl⟩; dsimp only
    rw [show nOptPhi j.1 = (Set.Ioo (j.1 : ℝ) (j.1 + 1)).indicator fun _ ↦ (1 : ℝ) by
      rw [nOptPhi_def]; rfl]
    exact memLp_indicator_const (ENNReal.ofReal p) measurableSet_Ioo.nullMeasurableSet (1 : ℝ)
      (Or.inr measure_Ioo_lt_top.ne)
  have hrepr : ∀ f ∈ nOptSubspace n n, ∃ c : Fin n → ℝ,
      f = fun t ↦ ∑ j : Fin n, c j * nOptPhi j.1 t := fun f hf ↦ by
    rw [nOptSubspace_diag_eq_span, Submodule.mem_span_range_iff_exists_fun] at hf
    rcases hf with ⟨c, rfl⟩; exact ⟨c, by ext t; simp [Finset.sum_apply, smul_eq_mul]⟩
  have hsum_eval : ∀ (d : Fin n → ℝ) {i : Fin n} {t : ℝ}, t ∈ Set.Ioo (i.1 : ℝ) (i.1 + 1) →
      ∑ j : Fin n, d j * nOptPhi j.1 t = d i := fun d {i t} hi ↦ by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [nOptPhi_disjoint_eval (fun h ↦ hji (Fin.ext h.symm)) hi, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ i) h), nOptPhi_apply, Set.indicator_of_mem hi,
      Pi.one_apply, mul_one]
  have hnorm_rpow_decomp : ∀ (c : Fin n → ℝ) (t : ℝ),
      ‖∑ j : Fin n, c j * nOptPhi j.1 t‖ ^ p = ∑ j : Fin n, ‖c j‖ ^ p * nOptPhi j.1 t := by
    intro c t
    by_cases ht : ∃ i : Fin n, t ∈ Set.Ioo (i.1 : ℝ) (i.1 + 1)
    · rcases ht with ⟨i, hi⟩
      rw [hsum_eval c hi, hsum_eval (fun j ↦ ‖c j‖ ^ p) hi]
    · push Not at ht
      rw [Finset.sum_eq_zero fun j _ ↦ by simp [nOptPhi_apply, ht j],
        Finset.sum_eq_zero fun j _ ↦ by simp [nOptPhi_apply, ht j],
        norm_zero, Real.zero_rpow hp_pos.ne']
  have hquad_p : ∀ (c : Fin n → ℝ),
      ∫ t : ℝ, ‖∑ j : Fin n, c j * nOptPhi j.1 t‖ ^ p = ∑ j : Fin n, ‖c j‖ ^ p := fun c ↦ by
    simp_rw [hnorm_rpow_decomp c]
    rw [integral_finsetSum Finset.univ fun j _ ↦
      (nOptSubspace_integrable n n _ (nOptPhi_mem_nOptSubspace j.2)).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, integral_nOptPhi, mul_one]
  refine ⟨finrank_nOptSubspace le_rfl, hmemLp, fun f hf hae ↦ ?_, fun f hf ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := hrepr f hf
    have hint0 : ∫ t : ℝ, ‖∑ j : Fin n, c j * nOptPhi j.1 t‖ ^ p = 0 :=
      integral_eq_zero_of_ae <| by
        filter_upwards [hae] with t ht
        have ht0 : ∑ j : Fin n, c j * nOptPhi j.1 t = 0 := ht
        rw [ht0, norm_zero, Real.zero_rpow hp_pos.ne']; rfl
    rw [hquad_p c] at hint0
    have hc0 : ∀ j : Fin n, c j = 0 := fun j ↦ by
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p).mp hint0 j (Finset.mem_univ j)
      by_contra hne
      exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) p).ne' hj0
    ext t; simp [hc0]
  · obtain ⟨c, rfl⟩ := hrepr f hf
    rw [hquad_p c]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_mem : (j.1 : ℝ) + 1 / 2 ∈ Set.Ioo (j.1 : ℝ) (j.1 + 1) := ⟨by linarith, by linarith⟩
    dsimp only; rw [hsum_eval c hj_mem, one_mul]

end Remarks

end Papers.arxiv_2511_15425

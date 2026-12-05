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

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2505_00726.Defs
public import Papers.arxiv_2505_00726.Isomorphism

import PaperLib.Algebra.Lie.Sl2Abelian
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Lie.Weights.Cartan
import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Lie.LeviDecomposition.Solvable
import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.Algebra.Lie.Weights.Dimension
import TauCeti.Algebra.Lie.Weights.Sl2System

/-!
# Classification of Complex CT Lie Algebras and Graph-Isomorphism Corollaries

Formalization of the Klep--Moravec classification of finite-dimensional complex commutative
transitive (CT) Lie algebras together with its non-commuting graph consequences for semisimple,
non-solvable, and non-semisimple complex Lie algebras with trivial center.

## Main declarations

- `Papers.arxiv_2505_00726.isCTLieAlgebra_sl_fin_two` and
  `Papers.arxiv_2505_00726.not_isLieAbelian_sl_fin_two`: $\mathfrak{sl}_2(K)$ is non-abelian CT
  whenever $\mathrm{char}(K) \neq 2$.
- `Papers.arxiv_2505_00726.nonempty_lieEquiv_sl_fin_two_of_isKilling_of_isCT`: Klep--Moravec
  Theorem 3.1 (every finite-dimensional non-abelian complex Lie algebra with non-degenerate Killing
  form that is CT is isomorphic to $\mathfrak{sl}_2(\mathbb{C})$).
- `Papers.arxiv_2505_00726.lieEquiv_sl_fin_two_of_isSemisimple_of_iso`: Corollary 3.7.
- `Papers.arxiv_2505_00726.isSimple_and_lieEquiv_sl_fin_two_of_not_isSolvable_of_isCT` and
  `Papers.arxiv_2505_00726.isSolvable_or_isSimple_of_isCT`: Klep--Moravec Theorem 4.1 (every
  finite-dimensional complex CT Lie algebra is either solvable or simple and isomorphic to
  $\mathfrak{sl}_2(\mathbb{C})$).
- `Papers.arxiv_2505_00726.lieEquiv_sl_fin_two_of_not_isSolvable_of_center_eq_bot_of_iso`:
  Corollary 3.8.
- `Papers.arxiv_2505_00726.isSolvable_of_not_isSemisimple_of_center_eq_bot_of_iso`:
  Corollary 3.9.

## Source correspondence

- `main.tex` (`arXiv:2505.00726`), Subsection `\ref{CT}`:
  Corollary `\label{CTsl2}` (Corollary 3.7), Corollary 3.8, and Corollary 3.9, invoking
  Klep--Moravec (2010), Theorems 3.1 and 4.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_00726

section Sl2Properties

/-- The special linear Lie algebra $\mathfrak{sl}_2(K)$ is commutative transitive over any
field $K$ with $\mathrm{char}(K) \neq 2$. -/
theorem isCTLieAlgebra_sl_fin_two (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    IsCTLieAlgebra (LieAlgebra.SpecialLinear.sl (Fin 2) K) := by
  rw [isCTLieAlgebra_iff]
  intro x y z _ hy _ hxy hyz
  have hyx : ⁅y, x⁆ = 0 := by rw [← lie_skew, hxy, neg_zero]
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
    (LieAlgebra.SpecialLinear.mem_span_singleton_of_lie_eq_zero h2 hy hyx)
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp
    (LieAlgebra.SpecialLinear.mem_span_singleton_of_lie_eq_zero h2 hy hyz)
  rw [← ha, ← hb, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- The special linear Lie algebra $\mathfrak{sl}_2(K)$ is non-abelian over every field $K$. -/
theorem not_isLieAbelian_sl_fin_two (K : Type*) [Field K] :
    ¬ IsLieAbelian (LieAlgebra.SpecialLinear.sl (Fin 2) K) := by
  intro hab
  have hne : TauCeti.slFinTwoBasis K 2 ≠ 0 := (TauCeti.slFinTwoBasis K).ne_zero 2
  apply hne
  rw [← TauCeti.lie_slFinTwoBasis_zero_one K]
  exact hab.trivial _ _

private lemma isSimple_sl_fin_two (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    LieAlgebra.IsSimple K (LieAlgebra.SpecialLinear.sl (Fin 2) K) where
  non_abelian := not_isLieAbelian_sl_fin_two K
  eq_bot_or_eq_top I := by
    rw [or_iff_not_imp_left]
    intro hI
    have hIsub : I.toSubmodule ≠ ⊥ := fun h ↦ hI (LieSubmodule.toSubmodule_injective h)
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIsub
    let e := TauCeti.slFinTwoBasis K 0
    let f := TauCeti.slFinTwoBasis K 1
    let h := TauCeti.slFinTwoBasis K 2
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    have h8 : (8 : K) ≠ 0 := by
      have : (8 : K) = 2 * 4 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h4
    have h2neg : -(2 : K) ≠ 0 := neg_ne_zero.mpr h2
    have hhe : ⁅h, e⁆ = (2 : K) • e := TauCeti.lie_slFinTwoBasis_two_zero K
    have hhf : ⁅h, f⁆ = -((2 : K) • f) := TauCeti.lie_slFinTwoBasis_two_one K
    have hef : ⁅e, f⁆ = h := TauCeti.lie_slFinTwoBasis_zero_one K
    have hx_eq : x = x.val 0 1 • e + x.val 1 0 • f + x.val 0 0 • h := by
      simpa [e, f, h, TauCeti.slFinTwoBasis_zero, TauCeti.slFinTwoBasis_one,
        TauCeti.slFinTwoBasis_two] using
        TauCeti.eq_smul_single_add_smul_single_add_smul_singleSubSingle x zero_ne_one
    have hhx : ⁅h, x⁆ = (2 * x.val 0 1) • e - (2 * x.val 1 0) • f := by
      conv_lhs => rw [hx_eq]
      simp only [lie_add, lie_smul, hhe, hhf, lie_self, smul_zero, add_zero, smul_neg,
        smul_smul, sub_eq_add_neg]
      congr 1
      · congr 1; ring
      · congr 1; congr 1; ring
    have hhhx : ⁅h, ⁅h, x⁆⁆ = (4 * x.val 0 1) • e + (4 * x.val 1 0) • f := by
      rw [hhx]
      simp only [lie_sub, lie_smul, hhe, hhf, smul_neg, smul_smul, sub_neg_eq_add]
      congr 1 <;> congr 1 <;> ring
    have hhx_mem : ⁅h, x⁆ ∈ I := I.lie_mem hxI
    have hhhx_mem : ⁅h, ⁅h, x⁆⁆ ∈ I := I.lie_mem hhx_mem
    have he_comb : (8 * x.val 0 1) • e = (2 : K) • ⁅h, x⁆ + ⁅h, ⁅h, x⁆⁆ := by
      rw [hhhx, hhx, smul_sub, smul_smul, smul_smul]
      have hsub : ((2 : K) * (2 * x.val 0 1)) • e - ((2 : K) * (2 * x.val 1 0)) • f +
          ((4 * x.val 0 1) • e + (4 * x.val 1 0) • f) =
          ((2 : K) * (2 * x.val 0 1) + 4 * x.val 0 1) • e +
          ((4 * x.val 1 0) - (2 : K) * (2 * x.val 1 0)) • f := by
        rw [add_smul, sub_smul]; abel
      rw [hsub]
      have h8eq : (2 : K) * (2 * x.val 0 1) + 4 * x.val 0 1 = 8 * x.val 0 1 := by ring
      have h0eq : 4 * x.val 1 0 - (2 : K) * (2 * x.val 1 0) = 0 := by ring
      rw [h8eq, h0eq, zero_smul, add_zero]
    have hf_comb : (8 * x.val 1 0) • f = ⁅h, ⁅h, x⁆⁆ - (2 : K) • ⁅h, x⁆ := by
      rw [hhhx, hhx, smul_sub, smul_smul, smul_smul]
      have hsub : (4 * x.val 0 1) • e + (4 * x.val 1 0) • f -
          (((2 : K) * (2 * x.val 0 1)) • e - ((2 : K) * (2 * x.val 1 0)) • f) =
          (4 * x.val 0 1 - (2 : K) * (2 * x.val 0 1)) • e +
          (4 * x.val 1 0 + (2 : K) * (2 * x.val 1 0)) • f := by
        rw [sub_smul, add_smul]; abel
      rw [hsub]
      have h0eq : 4 * x.val 0 1 - (2 : K) * (2 * x.val 0 1) = 0 := by ring
      have h8eq : 4 * x.val 1 0 + (2 : K) * (2 * x.val 1 0) = 8 * x.val 1 0 := by ring
      rw [h0eq, h8eq, zero_smul, zero_add]
    have hmem_of_smul : ∀ {c : K} {v : LieAlgebra.SpecialLinear.sl (Fin 2) K},
        c ≠ 0 → c • v ∈ I → v ∈ I := by
      intro c v hc hv
      have h1 := I.smul_mem c⁻¹ hv
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1
    have h_e_mem : ∀ (hmem : h ∈ I), e ∈ I := fun hmem ↦
      hmem_of_smul h2 (hhe ▸ lie_mem_left K _ I h e hmem)
    have h_f_mem : ∀ (hmem : h ∈ I), f ∈ I := fun hmem ↦ by
      have h1 : (-(2 : K)) • f ∈ I := by
        have hmem' := lie_mem_left K _ I h f hmem
        rwa [hhf, ← neg_smul] at hmem'
      exact hmem_of_smul h2neg h1
    have h_all : e ∈ I ∧ f ∈ I ∧ h ∈ I := by
      by_cases ha : x.val 0 1 ≠ 0
      · have heI : e ∈ I := hmem_of_smul (mul_ne_zero h8 ha) (by
          rw [he_comb]; exact I.add_mem (I.smul_mem _ hhx_mem) hhhx_mem)
        have hhI : h ∈ I := hef ▸ lie_mem_left K _ I e f heI
        exact ⟨heI, h_f_mem hhI, hhI⟩
      · by_cases hb : x.val 1 0 ≠ 0
        · have hfI : f ∈ I := hmem_of_smul (mul_ne_zero h8 hb) (by
            rw [hf_comb]; exact I.sub_mem hhhx_mem (I.smul_mem _ hhx_mem))
          have hhI : h ∈ I := hef ▸ I.lie_mem hfI
          exact ⟨h_e_mem hhI, hfI, hhI⟩
        · push Not at ha hb
          have hc : x.val 0 0 ≠ 0 := by
            intro hc
            apply hx0
            rw [hx_eq, ha, hb, hc, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
          have hhI : h ∈ I := by
            have hx_h : x = x.val 0 0 • h := by
              conv_lhs => rw [hx_eq, ha, hb, zero_smul, zero_smul, add_zero, zero_add]
            exact hmem_of_smul hc (hx_h ▸ hxI)
          exact ⟨h_e_mem hhI, h_f_mem hhI, hhI⟩
    rcases h_all with ⟨heI, hfI, hhI⟩
    rw [eq_top_iff]
    intro y _
    have hy_eq : y = y.val 0 1 • e + y.val 1 0 • f + y.val 0 0 • h := by
      simpa [e, f, h, TauCeti.slFinTwoBasis_zero, TauCeti.slFinTwoBasis_one,
        TauCeti.slFinTwoBasis_two] using
        TauCeti.eq_smul_single_add_smul_single_add_smul_singleSubSingle y zero_ne_one
    rw [hy_eq]
    exact I.add_mem (I.add_mem (I.smul_mem _ heI) (I.smul_mem _ hfI)) (I.smul_mem _ hhI)

private lemma isSimple_of_lieEquiv {K L L' : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [LieRing L'] [LieAlgebra K L'] (e : L ≃ₗ⁅K⁆ L') [LieAlgebra.IsSimple K L'] :
    LieAlgebra.IsSimple K L where
  non_abelian h := LieAlgebra.IsSimple.non_abelian K (L := L')
    ((lie_abelian_iff_equiv_lie_abelian e.symm).mpr h)
  eq_bot_or_eq_top I := by
    rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (I.map (e : L →ₗ⁅K⁆ L')) with hbot | htop
    · exact Or.inl (LieIdeal.bot_of_map_eq_bot e.injective hbot)
    · right
      rw [eq_top_iff]
      intro x _
      have hx : e x ∈ I.map (e : L →ₗ⁅K⁆ L') := by rw [htop]; trivial
      obtain ⟨y, hy⟩ := LieIdeal.mem_map_of_surjective e.surjective hx
      rw [← e.injective hy]
      exact y.2

end Sl2Properties

section ComplexClassification

/-- Every finite-dimensional non-abelian complex Lie algebra with non-degenerate Killing form that
is commutative transitive is isomorphic to $\mathfrak{sl}_2(\mathbb{C})$. -/
theorem nonempty_lieEquiv_sl_fin_two_of_isKilling_of_isCT
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [LieAlgebra.IsKilling ℂ L] (hna : ¬ IsLieAbelian L) (hCT : IsCTLieAlgebra L) :
    Nonempty (L ≃ₗ⁅ℂ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) := by
  classical
  have hntL : Nontrivial L := by
    rw [← not_subsingleton_iff_nontrivial]
    intro _
    exact hna inferInstance
  obtain ⟨x₀, hx₀⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℂ L
  let H : LieSubalgebra ℂ L := LieSubalgebra.engel ℂ x₀
  have : H.IsCartanSubalgebra := hx₀
  have hHpos : 0 < Module.finrank ℂ H := Module.finrank_pos
  have hroot_ne : H.root.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdim := TauCeti.finrank_eq_finrank_cartan_add_card_root H
    rw [hempty, Finset.card_empty, add_zero] at hdim
    have htop : H.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq hdim.symm
    apply hna
    refine ⟨fun x y ↦ ?_⟩
    have hxH : x ∈ H := by rw [← LieSubalgebra.mem_toSubmodule, htop]; trivial
    have hyH : y ∈ H := by rw [← LieSubalgebra.mem_toSubmodule, htop]; trivial
    exact LieSubalgebra.lie_eq_zero_of_mem hxH hyH
  obtain ⟨α, hα_mem⟩ := hroot_ne
  have hα : α.IsNonZero := H.isNonZero_coe_root ⟨α, hα_mem⟩
  have hH_le : Module.finrank ℂ H ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hrk := LinearMap.finrank_range_add_finrank_ker (α : H →ₗ[ℂ] ℂ)
    have hrng : Module.finrank ℂ (LinearMap.range (α : H →ₗ[ℂ] ℂ)) ≤ 1 := by
      simpa [Module.finrank_self ℂ] using
        Submodule.finrank_le (LinearMap.range (α : H →ₗ[ℂ] ℂ))
    have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker (α : H →ₗ[ℂ] ℂ)) := by omega
    have hker_ne : LinearMap.ker (α : H →ₗ[ℂ] ℂ) ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker_pos
      omega
    obtain ⟨h₀, hh₀_mem, hh₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hαh₀ : α h₀ = 0 := LinearMap.mem_ker.mp hh₀_mem
    have hne_zero_fn : (α : H → ℂ) ≠ 0 := hα
    obtain ⟨h₁, hαh₁⟩ : ∃ h₁ : H, α h₁ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne_zero_fn (funext hall)
    have hh₁_ne : h₁ ≠ 0 := by
      intro h0
      apply hαh₁
      rw [h0]
      exact (α : H →ₗ[ℂ] ℂ).map_zero
    obtain ⟨e, he_mem, he_ne⟩ := LieModule.Weight.exists_ne_zero α
    have hh₁h₀ : ⁅(h₁ : L), (h₀ : L)⁆ = 0 := LieSubalgebra.lie_eq_zero_of_mem h₁.2 h₀.2
    have hh₀e : ⁅(h₀ : L), e⁆ = 0 := by
      have hsm := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace he_mem h₀
      rw [LieSubalgebra.coe_bracket_of_module] at hsm
      rw [hsm, hαh₀, zero_smul]
    have hh₁e : ⁅(h₁ : L), e⁆ = 0 :=
      (isCTLieAlgebra_iff L).mp hCT (h₁ : L) (h₀ : L) e
        (by simp [hh₁_ne]) (by simp [hh₀_ne]) he_ne hh₁h₀ hh₀e
    have hsm1 : ⁅(h₁ : L), e⁆ = α h₁ • e := by
      have hsm := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace he_mem h₁
      rwa [LieSubalgebra.coe_bracket_of_module] at hsm
    rw [hsm1, smul_eq_zero] at hh₁e
    exact hh₁e.elim hαh₁ he_ne
  have hH_eq : Module.finrank ℂ H = 1 := by omega
  have hdual_eq : Module.finrank ℂ (Module.Dual ℂ H) = 1 := by
    rw [Subspace.dual_finrank_eq, hH_eq]
  have hα_lin : (α : H →ₗ[ℂ] ℂ) ≠ 0 := LieModule.Weight.coe_toLinear_ne_zero_iff.mpr hα
  have hspan_top : Submodule.span ℂ ({(α : H →ₗ[ℂ] ℂ)} : Set (Module.Dual ℂ H)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hα_lin, hdual_eq])
  have hroot_eq : H.root = {α, -α} := by
    ext β
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hβ_mem
      have hβ : β.IsNonZero := H.isNonZero_coe_root ⟨β, hβ_mem⟩
      have hmem : (β : H →ₗ[ℂ] ℂ) ∈
          Submodule.span ℂ ({(α : H →ₗ[ℂ] ℂ)} : Set (Module.Dual ℂ H)) := by
        rw [hspan_top]; trivial
      obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hmem
      have hfun : (β : H → ℂ) = k • (α : H → ℂ) := by
        ext x
        have hkx := DFunLike.congr_fun hk x
        simpa using hkx.symm
      exact (LieAlgebra.IsKilling.eq_neg_or_eq_of_eq_smul α β hβ k hfun).symm
    · rintro (rfl | rfl)
      · exact hα_mem
      · simpa [LieSubalgebra.root] using hα.neg
  have hroot_card : H.root.card = 2 := by
    rw [hroot_eq, Finset.card_pair (TauCeti.Weight.ne_neg_of_isNonZero hα)]
  have hL_dim : Module.finrank ℂ L = 3 := by
    rw [TauCeti.finrank_eq_finrank_cartan_add_card_root H, hH_eq, hroot_card]
  obtain ⟨x, hx⟩ := TauCeti.exists_isSl2System ℂ H (L := L)
  let t := hx.isSl2Triple α hα
  have hlin := TauCeti.linearIndependent_isSl2Triple (K := ℂ) t
  have htop : t.toLieSubalgebra ℂ = ⊤ := by
    apply LieSubalgebra.toSubmodule_injective
    apply Submodule.eq_top_of_finrank_eq
    have hle : Submodule.span ℂ
        (Set.range ![x α, x (-α), (LieAlgebra.IsKilling.coroot α : L)]) ≤
        (t.toLieSubalgebra ℂ).toSubmodule := by
      rw [Submodule.span_le]
      rintro y ⟨i, rfl⟩
      fin_cases i
      · exact t.e_mem_toLieSubalgebra
      · exact t.f_mem_toLieSubalgebra
      · exact t.h_mem_toLieSubalgebra
    have hfr : Module.finrank ℂ
        (Submodule.span ℂ (Set.range ![x α, x (-α), (LieAlgebra.IsKilling.coroot α : L)])) =
        3 := by
      rw [finrank_span_eq_card hlin, Fintype.card_fin]
    have hle_top : Module.finrank ℂ (t.toLieSubalgebra ℂ).toSubmodule ≤ Module.finrank ℂ L :=
      Submodule.finrank_le _
    have hle2 : 3 ≤ Module.finrank ℂ (t.toLieSubalgebra ℂ).toSubmodule := by
      rw [← hfr]; exact Submodule.finrank_mono hle
    omega
  let b := TauCeti.basisOfIsSl2Triple t htop
  have hb_ef : ⁅b 0, b 1⁆ = b 2 := by
    simpa [b] using t.lie_e_f
  have hb_he : ⁅b 2, b 0⁆ = (2 : ℂ) • b 0 := by
    simpa [b] using t.lie_h_e_smul ℂ
  have hb_hf : ⁅b 2, b 1⁆ = -((2 : ℂ) • b 1) := by
    simpa [b] using t.lie_lie_smul_f ℂ
  let sb := TauCeti.slFinTwoBasis ℂ
  let φ : L →ₗ⁅ℂ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
    TauCeti.lieHomOfSl2Basis b hb_ef hb_he hb_hf (sb 0) (sb 1) (sb 2)
      (TauCeti.lie_slFinTwoBasis_zero_one ℂ) (TauCeti.lie_slFinTwoBasis_two_zero ℂ)
      (TauCeti.lie_slFinTwoBasis_two_one ℂ)
  let ψ : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ L :=
    TauCeti.lieHomOfSl2Basis sb (TauCeti.lie_slFinTwoBasis_zero_one ℂ)
      (TauCeti.lie_slFinTwoBasis_two_zero ℂ) (TauCeti.lie_slFinTwoBasis_two_one ℂ)
      (b 0) (b 1) (b 2) hb_ef hb_he hb_hf
  have hleft : Function.LeftInverse ψ φ := by
    have hcomp : ψ.toLinearMap.comp φ.toLinearMap = LinearMap.id := by
      apply b.ext
      intro i
      change ψ (φ (b i)) = b i
      have hφi : φ (b i) = ![sb 0, sb 1, sb 2] i :=
        TauCeti.lieHomOfSl2Basis_apply b hb_ef hb_he hb_hf (sb 0) (sb 1) (sb 2)
          (TauCeti.lie_slFinTwoBasis_zero_one ℂ) (TauCeti.lie_slFinTwoBasis_two_zero ℂ)
          (TauCeti.lie_slFinTwoBasis_two_one ℂ) i
      have hψj : ∀ j : Fin 3, ψ (sb j) = ![b 0, b 1, b 2] j :=
        TauCeti.lieHomOfSl2Basis_apply sb (TauCeti.lie_slFinTwoBasis_zero_one ℂ)
          (TauCeti.lie_slFinTwoBasis_two_zero ℂ) (TauCeti.lie_slFinTwoBasis_two_one ℂ)
          (b 0) (b 1) (b 2) hb_ef hb_he hb_hf
      rw [hφi]
      fin_cases i
      · exact hψj 0
      · exact hψj 1
      · exact hψj 2
    intro v
    exact LinearMap.congr_fun hcomp v
  have hright : Function.RightInverse ψ φ := by
    have hcomp : φ.toLinearMap.comp ψ.toLinearMap = LinearMap.id := by
      apply sb.ext
      intro i
      change φ (ψ (sb i)) = sb i
      have hφj : ∀ j : Fin 3, φ (b j) = ![sb 0, sb 1, sb 2] j :=
        TauCeti.lieHomOfSl2Basis_apply b hb_ef hb_he hb_hf (sb 0) (sb 1) (sb 2)
          (TauCeti.lie_slFinTwoBasis_zero_one ℂ) (TauCeti.lie_slFinTwoBasis_two_zero ℂ)
          (TauCeti.lie_slFinTwoBasis_two_one ℂ)
      have hψi : ψ (sb i) = ![b 0, b 1, b 2] i :=
        TauCeti.lieHomOfSl2Basis_apply sb (TauCeti.lie_slFinTwoBasis_zero_one ℂ)
          (TauCeti.lie_slFinTwoBasis_two_zero ℂ) (TauCeti.lie_slFinTwoBasis_two_one ℂ)
          (b 0) (b 1) (b 2) hb_ef hb_he hb_hf i
      rw [hψi]
      fin_cases i
      · exact hφj 0
      · exact hφj 1
      · exact hφj 2
    intro w
    exact LinearMap.congr_fun hcomp w
  exact ⟨{ φ with invFun := ψ, left_inv := hleft, right_inv := hright }⟩

private lemma not_isLieAbelian_of_iso_sl_fin_two {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (e : nonCommutingGraph ℂ L ≃g
      nonCommutingGraph ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) :
    ¬ IsLieAbelian L := by
  intro hab
  obtain ⟨u, v, huv⟩ := (not_isLieAbelian_iff_exists_adj ℂ
    (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)).mp (not_isLieAbelian_sl_fin_two ℂ)
  have huv' : (nonCommutingGraph ℂ L).Adj (e.symm u) (e.symm v) :=
    e.symm.map_rel_iff.mpr huv
  exact (not_isLieAbelian_iff_exists_adj ℂ L).mpr ⟨e.symm u, e.symm v, huv'⟩ hab

/-- A finite-dimensional semisimple complex Lie algebra whose non-commuting graph is isomorphic
to $\Gamma_{\mathfrak{sl}_2(\mathbb{C})}$ is isomorphic to $\mathfrak{sl}_2(\mathbb{C})$. -/
theorem lieEquiv_sl_fin_two_of_isSemisimple_of_iso {L : Type*}
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsSemisimple ℂ L]
    (e : nonCommutingGraph ℂ L ≃g
      nonCommutingGraph ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) :
    Nonempty (L ≃ₗ⁅ℂ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) := by
  have htr : LieAlgebra.HasTrivialRadical ℂ L := LieAlgebra.IsSemisimple.instHasTrivialRadical
  have hZ : LieAlgebra.center ℂ L = ⊥ :=
    eq_bot_iff.mpr ((LieAlgebra.center_le_radical ℂ L).trans htr.radical_eq_bot.le)
  have hCTL : IsCTLieAlgebra L :=
    (isCTLieAlgebra_and_directlyIndecomposable_of_iso.{0, _, 0, 0, 0, 0} ℂ L hZ
      (not_isLieAbelian_sl_fin_two ℂ) (isCTLieAlgebra_sl_fin_two ℂ (by norm_num)) e).1
  have hna : ¬ IsLieAbelian L := not_isLieAbelian_of_iso_sl_fin_two e
  exact nonempty_lieEquiv_sl_fin_two_of_isKilling_of_isCT hna hCTL

/-- Every finite-dimensional non-solvable complex commutative transitive Lie algebra is simple
and isomorphic to $\mathfrak{sl}_2(\mathbb{C})$. -/
theorem isSimple_and_lieEquiv_sl_fin_two_of_not_isSolvable_of_isCT
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (hCT : IsCTLieAlgebra L) (hns : ¬ LieAlgebra.IsSolvable L) :
    LieAlgebra.IsSimple ℂ L ∧ Nonempty (L ≃ₗ⁅ℂ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) := by
  obtain ⟨S, hS⟩ := TauCeti.exists_leviComplement ℂ L
  have hS_ne : S ≠ ⊥ := by
    intro hbot
    have hRtop : LieAlgebra.radical ℂ L = ⊤ := by
      apply LieSubmodule.toSubmodule_injective
      have hsup := hS.sup_eq_top
      rw [hbot, LieSubalgebra.bot_toSubmodule, sup_bot_eq] at hsup
      simpa using hsup
    have hsolR : LieAlgebra.IsSolvable (LieAlgebra.radical ℂ L) :=
      LieAlgebra.radicalIsSolvable ℂ L
    have hsoltop : LieAlgebra.IsSolvable (⊤ : LieIdeal ℂ L) := hRtop ▸ hsolR
    exact hns ((LieAlgebra.solvable_iff_equiv_solvable LieIdeal.topEquiv).mp hsoltop)
  have hntS : Nontrivial S := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hsub
    apply hS_ne
    rw [eq_bot_iff]
    intro x hx
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : S) 0)
  have hKillS : LieAlgebra.IsKilling ℂ S :=
    LieAlgebra.isKilling_of_equiv ((LieAlgebra.radical ℂ L).quotientEquivOfIsCompl S hS)
  have hnaS : ¬ IsLieAbelian S := by
    rw [LieAlgebra.IsKilling.isLieAbelian_iff_subsingleton (R := ℂ)]
    exact not_subsingleton_iff_nontrivial.mpr hntS
  have hCTS : IsCTLieAlgebra S := by
    rw [isCTLieAlgebra_iff]
    intro x y z hx hy hz hxy hyz
    apply Subtype.ext
    have hxy' : ⁅(x : L), (y : L)⁆ = 0 := congrArg Subtype.val hxy
    have hyz' : ⁅(y : L), (z : L)⁆ = 0 := congrArg Subtype.val hyz
    exact (isCTLieAlgebra_iff L).mp hCT (x : L) (y : L) (z : L)
      (by simp [hx]) (by simp [hy]) (by simp [hz]) hxy' hyz'
  obtain ⟨eS⟩ := nonempty_lieEquiv_sl_fin_two_of_isKilling_of_isCT hnaS hCTS
  have ht0 : IsSl2Triple
      (LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ))
      (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ))
      (LieAlgebra.SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : ℂ)) :=
    TauCeti.isSl2Triple_single (R := ℂ) zero_ne_one
  let hS0 : S := eS.symm (LieAlgebra.SpecialLinear.singleSubSingle 0 1 1)
  let eS0 : S := eS.symm (LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1)
  let fS0 : S := eS.symm (LieAlgebra.SpecialLinear.single 1 0 one_ne_zero 1)
  have htS : IsSl2Triple hS0 eS0 fS0 :=
    ht0.map (eS.symm : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ S)
      (by
        intro h0
        apply ht0.h_ne_zero
        exact eS.symm.injective (h0.trans (map_zero _).symm))
  have hR_bot : LieAlgebra.radical ℂ L = ⊥ := by
    by_contra hR_ne
    let A := LieAlgebra.derivedAbelianOfIdeal (LieAlgebra.radical ℂ L)
    have hA_ne : A ≠ ⊥ := by
      intro hbot
      exact hR_ne ((LieAlgebra.abelian_of_solvable_ideal_eq_bot_iff
        (LieAlgebra.radical ℂ L)).mp hbot)
    have hntA : Nontrivial A := by
      rw [← not_subsingleton_iff_nontrivial]
      intro hsub
      apply hA_ne
      rw [eq_bot_iff]
      intro x hx
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : A) 0)
    have habA : IsLieAbelian A := LieAlgebra.abelian_derivedAbelianOfIdeal _
    obtain ⟨_, m₁, hm₁_ne, hP₁⟩ := htS.exists_hasPrimitiveVectorWith (R := ℂ) (L := S) (M := A)
    obtain ⟨_, m₂, hm₂_ne, hP₂⟩ :=
      htS.symm.exists_hasPrimitiveVectorWith (R := ℂ) (L := S) (M := A)
    have he0 : (eS0 : L) ≠ 0 := by simp [htS.e_ne_zero]
    have hf0 : (fS0 : L) ≠ 0 := by simp [htS.f_ne_zero]
    have hh0 : (hS0 : L) ≠ 0 := by simp [htS.h_ne_zero]
    have hm₁L : (m₁ : L) ≠ 0 := by simp [hm₁_ne]
    have hm₂L : (m₂ : L) ≠ 0 := by simp [hm₂_ne]
    have hem₁ : ⁅(eS0 : L), (m₁ : L)⁆ = 0 := by
      have h := congrArg Subtype.val hP₁.lie_e
      simpa [LieSubalgebra.coe_bracket_of_module] using h
    have hfm₂ : ⁅(fS0 : L), (m₂ : L)⁆ = 0 := by
      have h := congrArg Subtype.val hP₂.lie_e
      simpa [LieSubalgebra.coe_bracket_of_module] using h
    have hcomm_e : ∀ w : A, (w : L) ≠ 0 → ⁅(eS0 : L), (w : L)⁆ = 0 := by
      intro w hw0
      have hm₁w : ⁅(m₁ : L), (w : L)⁆ = 0 :=
        LieIdeal.lie_eq_zero_of_mem m₁.2 w.2
      exact (isCTLieAlgebra_iff L).mp hCT (eS0 : L) (m₁ : L) (w : L) he0 hm₁L hw0 hem₁ hm₁w
    have hcomm_f : ∀ w : A, (w : L) ≠ 0 → ⁅(fS0 : L), (w : L)⁆ = 0 := by
      intro w hw0
      have hm₂w : ⁅(m₂ : L), (w : L)⁆ = 0 :=
        LieIdeal.lie_eq_zero_of_mem m₂.2 w.2
      exact (isCTLieAlgebra_iff L).mp hCT (fS0 : L) (m₂ : L) (w : L) hf0 hm₂L hw0 hfm₂ hm₂w
    have hhm₁ : ⁅(hS0 : L), (m₁ : L)⁆ = 0 := by
      have hhef : (hS0 : L) = ⁅(eS0 : L), (fS0 : L)⁆ := by
        simpa [LieSubalgebra.coe_bracket] using (congrArg Subtype.val htS.lie_e_f).symm
      rw [hhef, lie_lie, hcomm_f m₁ hm₁L, hcomm_e m₁ hm₁L, lie_zero, lie_zero, sub_zero]
    have hm₁e : ⁅(m₁ : L), (eS0 : L)⁆ = 0 := by rw [← lie_skew, hem₁, neg_zero]
    have hhe_zero : ⁅(hS0 : L), (eS0 : L)⁆ = 0 :=
      (isCTLieAlgebra_iff L).mp hCT (hS0 : L) (m₁ : L) (eS0 : L) hh0 hm₁L he0 hhm₁ hm₁e
    have hhe_two : ⁅(hS0 : L), (eS0 : L)⁆ = (2 : ℂ) • (eS0 : L) := by
      simpa [LieSubalgebra.coe_bracket] using congrArg Subtype.val (htS.lie_h_e_smul ℂ)
    rw [hhe_two, smul_eq_zero] at hhe_zero
    exact hhe_zero.elim (by norm_num) he0
  have hStop : S = ⊤ := by
    apply LieSubalgebra.toSubmodule_injective
    have hsup := hS.sup_eq_top
    rw [hR_bot, LieSubmodule.bot_toSubmodule, bot_sup_eq] at hsup
    exact hsup
  let eSL : S ≃ₗ⁅ℂ⁆ L := (LieEquiv.ofEq S ⊤ (by rw [hStop])).trans LieSubalgebra.topEquiv
  let eL : L ≃ₗ⁅ℂ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ := eSL.symm.trans eS
  have : LieAlgebra.IsSimple ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :=
    isSimple_sl_fin_two ℂ (by norm_num)
  exact ⟨isSimple_of_lieEquiv eL, ⟨eL⟩⟩

/-- Every finite-dimensional complex commutative transitive Lie algebra is either solvable or
simple. -/
theorem isSolvable_or_isSimple_of_isCT
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (hCT : IsCTLieAlgebra L) :
    LieAlgebra.IsSolvable L ∨ LieAlgebra.IsSimple ℂ L := by
  by_cases hs : LieAlgebra.IsSolvable L
  · exact Or.inl hs
  · exact Or.inr (isSimple_and_lieEquiv_sl_fin_two_of_not_isSolvable_of_isCT hCT hs).1

/-- A finite-dimensional non-solvable complex Lie algebra with trivial center whose non-commuting
graph is isomorphic to $\Gamma_{\mathfrak{sl}_2(\mathbb{C})}$ is isomorphic to
$\mathfrak{sl}_2(\mathbb{C})$. -/
theorem lieEquiv_sl_fin_two_of_not_isSolvable_of_center_eq_bot_of_iso {L : Type*}
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (hns : ¬ LieAlgebra.IsSolvable L) (hZ : LieAlgebra.center ℂ L = ⊥)
    (e : nonCommutingGraph ℂ L ≃g
      nonCommutingGraph ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) :
    Nonempty (L ≃ₗ⁅ℂ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) := by
  have hCTL : IsCTLieAlgebra L :=
    (isCTLieAlgebra_and_directlyIndecomposable_of_iso.{0, _, 0, 0, 0, 0} ℂ L hZ
      (not_isLieAbelian_sl_fin_two ℂ) (isCTLieAlgebra_sl_fin_two ℂ (by norm_num)) e).1
  exact (isSimple_and_lieEquiv_sl_fin_two_of_not_isSolvable_of_isCT hCTL hns).2

/-- A finite-dimensional non-semisimple complex Lie algebra with trivial center whose
non-commuting graph is isomorphic to $\Gamma_{\mathfrak{g}}$ for a non-abelian CT Lie algebra
$\mathfrak{g}$ over a field $K_2$ is solvable. -/
theorem isSolvable_of_not_isSemisimple_of_center_eq_bot_of_iso {L : Type*}
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {K₂ : Type*} {𝔤 : Type*} [Field K₂] [LieRing 𝔤] [LieAlgebra K₂ 𝔤]
    (hnss : ¬ LieAlgebra.IsSemisimple ℂ L) (hZ : LieAlgebra.center ℂ L = ⊥)
    (hna : ¬ IsLieAbelian 𝔤) (hCT𝔤 : IsCTLieAlgebra 𝔤)
    (e : nonCommutingGraph ℂ L ≃g nonCommutingGraph K₂ 𝔤) :
    LieAlgebra.IsSolvable L := by
  have hCTL : IsCTLieAlgebra L :=
    (isCTLieAlgebra_and_directlyIndecomposable_of_iso.{0, _, _, _, 0, 0} ℂ L hZ
      hna hCT𝔤 e).1
  rcases isSolvable_or_isSimple_of_isCT hCTL with hs | hsim
  · exact hs
  · exact absurd (@LieAlgebra.IsSimple.instIsSemisimple ℂ L _ _ _ hsim) hnss

end ComplexClassification

end Papers.arxiv_2505_00726

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaofeng Guan, Gaojun Luo, Lan Luo,
   Yangyang Fei, Hong Wang, "Generalized Repetition Codes and Their Application to HARQ",
   arXiv:2511.15207 (v1), https://arxiv.org/abs/2511.15207. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BSymbol
public import PaperLib.InformationTheory.Coding.ProjectiveHamming
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Papers.arxiv_2511_15207.RepetitionDefs
public import TauCeti.InformationTheory.Coding.Equivalence

import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Singleton and Griesmer Bounds, Projective Flat Expansion, and Code Bridges

Fundamental bounds, projective flat-expansion geometry, and structural equivalences for linear
block metric codes and generalized repetition codes (`arXiv:2511.15207v1`):

* **Singleton bounds**: `blockSingletonBound` (Lemma 1) and
  `bSymbolSingletonBound` (Lemma 2).
* **Projective flat expansion & Griesmer bound**: `projExpandMap`, `projExpandGenMatrix`
  ($\mathfrak{X}_m(\mathcal{G}_m)$), `projExpandCode` ($\mathfrak{X}_m(\mathcal{C})$),
  `projExpandCode_parameters_and_weightDistribution` (Lemma 4), and
  `blockGriesmerBound_le_mul_projSum` (Lemma 3).
* **$b$-symbol, classical repetition, Hamming, and $\mathbb{F}_{q^m}$-extension bridges**:
  `toBlockArray_regularTypeIGRCMap_cyclicShiftPerm`,
  `regularTypeIGRC_cyclicShiftPerm_equiv_bSymbol`, `blockMinDist_typeIGRCCode_const_one`,
  `hammingMinDist_typeIGRCCode`, and `restrictExtensionFieldCode` (`[(n, m), m k_l, d_l]_q`).

## Source correspondence

* Section II.A–C (`\label{Singleton_bound}`,
  lines 287–344), Section III.A (lines 430, 465–469), and Section IV.A (`\label{expand_flats}`,
  lines 1005–1023) of `arXiv:2511.15207v1`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2511_15207

private lemma eq_finProdFinEquiv_of_symm_eq {m n : ℕ} {k : Fin (m * n)} {r : Fin m} {i : Fin n}
    (h : finProdFinEquiv.symm k = (r, i)) : k = finProdFinEquiv (r, i) :=
  (finProdFinEquiv.apply_symm_apply k).symm.trans (congrArg finProdFinEquiv h)

private lemma hammingDist_eq_hammingNorm_sub_pi {ι F : Type*} [Fintype ι] [AddGroup F]
    [DecidableEq F] (x y : ι → F) : hammingDist x y = hammingNorm (x - y) := by
  simp only [hammingDist, hammingNorm, Pi.sub_apply, sub_ne_zero]

/-! ### 1. Singleton bounds for block-metric and $b$-symbol codes -/

section SingletonBounds

private lemma card_filter_ge_fin {k n : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ k ≤ j.1).card = n - k := by
  let f : Fin (n - k) → Fin n := fun t ↦ finCongr (Nat.add_sub_cancel' hk) (Fin.natAdd k t)
  have hf : Function.Injective f :=
    (finCongr (Nat.add_sub_cancel' hk)).injective.comp (Fin.natAdd_injective (n - k) k)
  have heq : (Finset.univ.filter fun j : Fin n ↦ k ≤ j.1) = Finset.univ.image f := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hj ↦ ⟨⟨j.1 - k, by omega⟩, Fin.ext (by simp [f]; omega)⟩,
      fun ⟨t, h⟩ ↦ h ▸ by simp [f]⟩
  rw [heq, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

/-- **Block-metric Singleton bound**: for `1 ≤ m` and `C ≠ ⊥`,
`m * blockMinDist m n C ≤ m * n - Module.finrank F C + m` and
`(blockMinDist m n C : ℚ) ≤ n - (Module.finrank F C : ℚ) / m + 1`. -/
theorem blockSingletonBound {F : Type*} [Field F] [DecidableEq F] {m n : ℕ} (hm : 1 ≤ m)
    {C : TauCeti.LinearCode F (Fin (m * n))} (hC : C ≠ ⊥) :
    m * blockMinDist m n (C : Set (Fin (m * n) → F)) ≤ m * n - Module.finrank F C + m ∧
      (blockMinDist m n (C : Set (Fin (m * n) → F)) : ℚ) ≤
        n - (Module.finrank F C : ℚ) / m + 1 := by
  set d := blockMinDist m n (C : Set (Fin (m * n) → F))
  obtain ⟨c₀, _, hc₀0, hc₀w⟩ := exists_blockWeight_eq_blockMinDist hC
  have hd_pos : 1 ≤ d := by
    change 1 ≤ blockMinDist m n (C : Set (Fin (m * n) → F))
    rw [← hc₀w]; exact Nat.succ_le_of_lt ((blockWeight_pos_iff m n).mpr hc₀0)
  have hd_le : d ≤ n := blockMinDist_le_card (C : Set (Fin (m * n) → F))
  set k₀ := n - (d - 1); have hk₀_le : k₀ ≤ n := Nat.sub_le n (d - 1)
  let res : C →ₗ[F] (Fin k₀ → Fin m → F) :=
    { toFun := fun c i r ↦ c.1 (finProdFinEquiv (r, Fin.castLE hk₀_le i))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hres_inj : Function.Injective res := by
    rw [injective_iff_map_eq_zero]; intro c hc; by_contra hc0
    have hle : d ≤ blockWeight m n c.1 :=
      (le_blockMinDist_iff_blockWeight hC).mp le_rfl c.1 c.2 (fun h ↦ hc0 (Subtype.ext h))
    have hsub : (Finset.univ.filter fun j : Fin n ↦
        ∃ r : Fin m, c.1 (finProdFinEquiv (r, j)) ≠ 0) ⊆
        Finset.univ.filter fun j : Fin n ↦ k₀ ≤ j.1 := by
      intro j hj; rw [Finset.mem_filter] at hj ⊢; refine ⟨Finset.mem_univ j, ?_⟩
      by_contra hlt; push Not at hlt; obtain ⟨r, hr⟩ := hj.2
      exact hr (congrFun (congrFun hc ⟨j.1, hlt⟩) r)
    have hwt : blockWeight m n c.1 ≤ n - k₀ := by
      rw [blockWeight_def]
      exact (Finset.card_le_card hsub).trans_eq (card_filter_ge_fin hk₀_le)
    omega
  have hfin : Module.finrank F C ≤ (n - (d - 1)) * m := by
    simpa [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card, k₀] using
      LinearMap.finrank_le_finrank_of_injective hres_inj
  have hnat : m * d ≤ m * n - Module.finrank F C + m := by
    have hmul_sub : (n - (d - 1)) * m = m * n - m * (d - 1) := by
      rw [Nat.sub_mul, mul_comm n m, mul_comm (d - 1) m]
    have hmd_le : m * (d - 1) ≤ m * n := Nat.mul_le_mul_left m (by omega)
    have hmd_succ : m * d = m * (d - 1) + m := by
      conv_lhs => rw [← Nat.sub_add_cancel hd_pos, mul_add, mul_one]
    omega
  refine ⟨hnat, ?_⟩
  have hm_pos : (0 : ℚ) < m := Nat.cast_pos.mpr hm
  have hfinQ : (Module.finrank F C : ℚ) ≤ ((n : ℚ) - (d : ℚ) + 1) * (m : ℚ) := by
    have h1 : (Module.finrank F C : ℚ) ≤ (((n - (d - 1)) * m : ℕ) : ℚ) := Nat.cast_le.mpr hfin
    have h2 : (((n - (d - 1)) * m : ℕ) : ℚ) = ((n : ℚ) - (d : ℚ) + 1) * (m : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : d - 1 ≤ n), Nat.cast_sub hd_pos, Nat.cast_one]
      ring
    linarith
  linarith [(div_le_iff₀ hm_pos).mpr hfinQ]

/-- **$b$-symbol Singleton bound**: for `1 ≤ b ≤ n` and `C ≠ ⊥`,
`TauCeti.bSymbolMinDist b (C : Set (Fin n → F)) ≤ n - Module.finrank F C + b`. -/
theorem bSymbolSingletonBound {F : Type*} [Field F] [DecidableEq F] {b n : ℕ}
    (hb : 1 ≤ b) (hbn : b ≤ n) {C : TauCeti.LinearCode F (Fin n)} (hC : C ≠ ⊥) :
    TauCeti.bSymbolMinDist b (C : Set (Fin n → F)) ≤ n - Module.finrank F C + b := by
  obtain ⟨c₀, hc₀, hc₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have hn_pos : 0 < n := lt_of_lt_of_le (by omega : 0 < b) hbn
  set k := Module.finrank F C
  have hk_le : k ≤ n := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using Submodule.finrank_le C
  by_cases hkb : k ≤ b
  · have hle0 : TauCeti.bSymbolMinDist b (C : Set (Fin n → F)) ≤ TauCeti.bSymbolWeight b c₀ := by
      simpa [TauCeti.bSymbolDist_zero_left] using
        TauCeti.bSymbolMinDist_le (b := b) C.zero_mem hc₀ hc₀_ne.symm
    exact (hle0.trans (TauCeti.bSymbolWeight_le b c₀)).trans (by omega)
  · push Not at hkb
    let res : C →ₗ[F] (Fin (k - 1) → F) :=
      { toFun := fun c i ↦ c.1 (Fin.castLE (by omega) i)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hnot_inj : ¬ Function.Injective res := fun hinj ↦ by
      have hfin := LinearMap.finrank_le_finrank_of_injective hinj
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hfin; omega
    rw [injective_iff_map_eq_zero] at hnot_inj; push Not at hnot_inj
    obtain ⟨c, hc0, hcne⟩ := hnot_inj
    have hc_ne : c.1 ≠ 0 := fun h ↦ hcne (Subtype.ext h)
    have hc_zero : ∀ j : Fin n, j.1 < k - 1 → c.1 j = 0 := fun j hj ↦ by
      simpa [res] using congrFun hc0 ⟨j.1, hj⟩
    have : NeZero n := ⟨Nat.ne_of_gt hn_pos⟩
    have hsub : (Finset.univ.filter fun i : Fin n ↦ TauCeti.bSymbolRead b n c.1 i ≠ 0) ⊆
        Finset.univ.filter fun i : Fin n ↦ k - b ≤ i.1 := by
      intro i hi; rw [Finset.mem_filter] at hi ⊢; refine ⟨Finset.mem_univ i, ?_⟩
      by_contra hlt; push Not at hlt; apply hi.2; ext j
      rw [TauCeti.bSymbolRead_apply_val, Pi.zero_apply]
      have hmod : (i.1 + j.1) % n = i.1 + j.1 := Nat.mod_eq_of_lt (by omega)
      have hlt' : i.1 + j.1 < k - 1 := by omega
      exact hc_zero ⟨(i.1 + j.1) % n, Nat.mod_lt _ hn_pos⟩ (by simpa [hmod] using hlt')
    have hwt : TauCeti.bSymbolWeight b c.1 ≤ n - k + b := by
      rw [TauCeti.bSymbolWeight_def, hammingNorm]
      exact (Finset.card_le_card hsub).trans_eq (by rw [card_filter_ge_fin (by omega)]; omega)
    exact (by simpa [TauCeti.bSymbolDist_zero_left] using
      TauCeti.bSymbolMinDist_le (b := b) C.zero_mem c.2 hc_ne.symm :
        TauCeti.bSymbolMinDist b (C : Set (Fin n → F)) ≤ TauCeti.bSymbolWeight b c.1).trans hwt

end SingletonBounds

/-! ### 2. Projective flat expansion (Definition 3 & Lemma 4) and block Griesmer bound (Lemma 3) -/

section ProjectiveExpansionAndGriesmer

/-- Projective column-expansion linear map sending `v : Fin (m * n) → F` to
`(p, j) ↦ ∑ r : Fin m, p.rep r * v (finProdFinEquiv (r, j))`. -/
noncomputable def projExpandMap (F : Type*) [Field F] (m n : ℕ) :
    (Fin (m * n) → F) →ₗ[F] (Projectivization F (Fin m → F) × Fin n → F) where
  toFun v pj := ∑ r : Fin m, pj.1.rep r * v (finProdFinEquiv (r, pj.2))
  map_add' u v := by ext ⟨p, j⟩; simp [mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    ext ⟨p, j⟩; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Definitional expansion of `projExpandMap`. -/
theorem projExpandMap_def (F : Type*) [Field F] (m n : ℕ) (v : Fin (m * n) → F) :
    projExpandMap F m n v =
      fun pj ↦ ∑ r : Fin m, pj.1.rep r * v (finProdFinEquiv (r, pj.2)) := by rfl

/-- Pointwise evaluation of `projExpandMap`. -/
@[simp, grind =] theorem projExpandMap_apply (F : Type*) [Field F] (m n : ℕ)
    (v : Fin (m * n) → F) (p : Projectivization F (Fin m → F)) (j : Fin n) :
    projExpandMap F m n v (p, j) = ∑ r : Fin m, p.rep r * v (finProdFinEquiv (r, j)) := by rfl

/-- Projective generator-matrix expansion $\mathfrak{X}_m(\mathcal{G}_m)$ from Section IV.A
(Definition 3, lines 1005–1010), joining $\mathbf{p} \circ \mathcal{G}_m = \sum_{r=0}^{m-1}
\alpha_r G_r$ across all points $\mathbf{p} \in PG(m - 1, q)$. -/
noncomputable def projExpandGenMatrix {F : Type*} [Field F] {k m n : ℕ}
    (G : Fin m → Matrix (Fin k) (Fin n) F) :
    Matrix (Fin k) (Projectivization F (Fin m → F) × Fin n) F :=
  Matrix.of fun u pj ↦ (∑ r : Fin m, pj.1.rep r • G r) u pj.2

/-- Entry evaluation of `projExpandGenMatrix`. -/
@[simp, grind =] theorem projExpandGenMatrix_apply {F : Type*} [Field F] {k m n : ℕ}
    (G : Fin m → Matrix (Fin k) (Fin n) F) (u : Fin k)
    (p : Projectivization F (Fin m → F)) (j : Fin n) :
    projExpandGenMatrix G u (p, j) = ∑ r : Fin m, p.rep r * G r u j := by
  simp [projExpandGenMatrix, Matrix.sum_apply, smul_eq_mul]

/-- Projectively expanded linear code $\mathfrak{X}_m(\mathcal{C})$ of an $[(n, m), k]_q$ linear
block metric code $\mathcal{C}$ (Definition 3, lines 1005–1010). -/
noncomputable def projExpandCode {F : Type*} [Field F] {m n : ℕ}
    (C : TauCeti.LinearCode F (Fin (m * n))) :
    TauCeti.LinearCode F (Projectivization F (Fin m → F) × Fin n) :=
  C.map (projExpandMap F m n)

/-- Definitional expansion of `projExpandCode`. -/
theorem projExpandCode_def {F : Type*} [Field F] {m n : ℕ}
    (C : TauCeti.LinearCode F (Fin (m * n))) :
    projExpandCode C = C.map (projExpandMap F m n) := by rfl

/-- For a block generator matrix `G_m = (G_0, ..., G_{m-1})`, `projExpandCode` coincides with the
code generated by `projExpandGenMatrix G`. -/
theorem projExpandCode_generatedBy_eq {F : Type*} [Field F] {k m n : ℕ}
    (G : Fin m → Matrix (Fin k) (Fin n) F) :
    projExpandCode
        ((Matrix.of fun u idx ↦
          let p := finProdFinEquiv.symm idx; G p.1 u p.2).generatedBy) =
      (projExpandGenMatrix G).generatedBy := by
  let Gm : Matrix (Fin k) (Fin (m * n)) F :=
    Matrix.of fun u idx ↦ let p := finProdFinEquiv.symm idx; G p.1 u p.2
  have hmul : ∀ u : Fin k → F, projExpandMap F m n (u ᵥ* Gm) = u ᵥ* projExpandGenMatrix G := by
    intro u; ext ⟨p, j⟩
    rw [projExpandMap_apply, Matrix.vecMul_apply, dotProduct]
    have lhs_eq : (∑ r : Fin m, p.rep r * (u ᵥ* Gm) (finProdFinEquiv (r, j))) =
        ∑ r : Fin m, ∑ i : Fin k, p.rep r * (u i * G r i j) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hv : (u ᵥ* Gm) (finProdFinEquiv (r, j)) = ∑ i : Fin k, u i * G r i j := by
        rw [Matrix.vecMul_apply, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.col_apply, Gm, Matrix.of_apply, Equiv.symm_apply_apply]
      rw [hv, Finset.mul_sum]
    have rhs_eq : (∑ i : Fin k, u i * projExpandGenMatrix G i (p, j)) =
        ∑ i : Fin k, ∑ r : Fin m, u i * (p.rep r * G r i j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [projExpandGenMatrix_apply, Finset.mul_sum]
    simp only [Matrix.col_apply]
    rw [lhs_eq, rhs_eq, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  ext y; rw [projExpandCode_def, Submodule.mem_map, Matrix.mem_generatedBy_iff]; constructor
  · rintro ⟨v, hv, rfl⟩; obtain ⟨u, rfl⟩ := Matrix.mem_generatedBy_iff.mp hv
    exact ⟨u, (hmul u).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u ᵥ* Gm, Matrix.mem_generatedBy_iff.mpr ⟨u, rfl⟩, hmul u⟩

/-- **Projective expansion weight identity**:
`hammingNorm (projExpandMap F m n v) = Fintype.card F ^ (m - 1) * blockWeight m n v`. -/
theorem hammingNorm_projExpandMap {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (m n : ℕ) [Fintype (Projectivization F (Fin m → F))] (v : Fin (m * n) → F) :
    hammingNorm (projExpandMap F m n v) = Fintype.card F ^ (m - 1) * blockWeight m n v := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hemp : IsEmpty (Projectivization F (Fin 0 → F)) :=
      Projectivization.isEmpty_of_subsingleton F (Fin 0 → F)
    simp [hammingNorm, blockWeight_def]
  · have hnt : Nontrivial (Fin m → F) :=
      ⟨⟨fun _ ↦ 1, 0, fun h ↦ one_ne_zero (congrFun h ⟨0, hm⟩)⟩⟩
    have hsum_prod : hammingNorm (projExpandMap F m n v) =
        ∑ j : Fin n, ∑ p : Projectivization F (Fin m → F),
          if projExpandMap F m n v (p, j) ≠ 0 then 1 else 0 := by
      rw [hammingNorm, Finset.card_filter, Fintype.sum_prod_type_right]
    rw [hsum_prod, blockWeight_def, Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let φ : Module.Dual F (Fin m → F) :=
      { toFun := fun x ↦ ∑ r : Fin m, x r * v (finProdFinEquiv (r, j))
        map_add' := fun x y ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun a x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by ring }
    have hev : (∑ p : Projectivization F (Fin m → F),
        if projExpandMap F m n v (p, j) ≠ 0 then 1 else 0) =
        hammingNorm (TauCeti.projectiveEvalLinearMap F (Fin m → F) φ) := by
      simp only [hammingNorm, Finset.card_filter, TauCeti.projectiveEvalLinearMap_apply,
        projExpandMap_apply, φ]; rfl
    rw [hev]; by_cases hφ : φ = 0
    · have hnone : ¬ ∃ r : Fin m, v (finProdFinEquiv (r, j)) ≠ 0 := by
        push Not; intro r
        have hr := congrArg (fun f : Module.Dual F (Fin m → F) ↦
          f fun r' ↦ if r' = r then 1 else 0) hφ
        simpa only [φ, LinearMap.coe_mk, AddHom.coe_mk, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, LinearMap.zero_apply] using hr
      rw [hφ, map_zero, hammingNorm_zero]
      split_ifs
      exact (mul_zero _).symm
    · have hex : ∃ r : Fin m, v (finProdFinEquiv (r, j)) ≠ 0 := by
        by_contra hnone; push Not at hnone; apply hφ; ext x; simp [φ, hnone]
      rw [TauCeti.hammingNorm_projectiveEvalLinearMap hφ, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin]
      split_ifs
      exact (mul_one _).symm

/-- Distance scaling under `projExpandMap`. -/
theorem hammingDist_projExpandMap {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (m n : ℕ) [Fintype (Projectivization F (Fin m → F))] (u v : Fin (m * n) → F) :
    hammingDist (projExpandMap F m n u) (projExpandMap F m n v) =
      Fintype.card F ^ (m - 1) * blockDist m n u v := by
  rw [hammingDist_eq_hammingNorm_sub_pi, ← map_sub, hammingNorm_projExpandMap,
    blockDist_eq_blockWeight_sub]

/-- `projExpandMap F m n` is injective for every `m, n : ℕ`. -/
theorem projExpandMap_injective (F : Type*) [Field F] (m n : ℕ) :
    Function.Injective (projExpandMap F m n) := by
  rw [injective_iff_map_eq_zero]; intro v hv; ext k
  rcases hpi : finProdFinEquiv.symm k with ⟨r₀, j⟩
  rw [eq_finProdFinEquiv_of_symm_eq hpi]
  let e : Fin m → F := fun r ↦ if r = r₀ then 1 else 0
  have he : e ≠ 0 := fun h ↦ by have hr₀ := congrFun h r₀; simp [e] at hr₀
  let p : Projectivization F (Fin m → F) := Projectivization.mk F e he
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F e he
  have hrep : p.rep = (a : F) • e := by simpa [p, Units.smul_def] using ha.symm
  have hpj := congrFun hv (p, j)
  rw [projExpandMap_apply, Pi.zero_apply, Finset.sum_eq_single r₀] at hpj
  · simp only [hrep, Pi.smul_apply, smul_eq_mul, e, ↓reduceIte, mul_one] at hpj
    exact (mul_eq_zero.mp hpj).resolve_left a.ne_zero
  · intro r _ hr; simp [hrep, e, hr]
  · exact fun h ↦ False.elim (h (Finset.mem_univ r₀))

/-- **Lemma 4 (parameters & weight distribution of $\mathfrak{X}_m(\mathcal{C})$)**:
`projExpandCode C` has ambient length `n * projSum q m`, dimension
`Module.finrank F C`, minimum Hamming distance `q ^ (m - 1) * blockMinDist m n C` (for `C ≠ ⊥`),
and weight distribution magnified by `q ^ (m - 1)` (the count of codewords of Hamming weight
`q ^ (m - 1) * w` in `projExpandCode C` equals the count of codewords of block weight `w` in `C`).
-/
theorem projExpandCode_parameters_and_weightDistribution
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m n : ℕ}
    (C : TauCeti.LinearCode F (Fin (m * n))) :
    Nat.card (Projectivization F (Fin m → F) × Fin n) = n * projSum (Fintype.card F) m ∧
      Module.finrank F (projExpandCode C) = Module.finrank F C ∧
      (C ≠ ⊥ →
        let _ : Fintype (Projectivization F (Fin m → F)) := Fintype.ofFinite _
        (projExpandCode C : Set (Projectivization F (Fin m → F) × Fin n → F)).hammingMinDist =
          Fintype.card F ^ (m - 1) * blockMinDist m n (C : Set (Fin (m * n) → F))) ∧
      ∀ w : ℕ,
        let _ : Fintype (Projectivization F (Fin m → F)) := Fintype.ofFinite _
        Nat.card {y : projExpandCode C // hammingNorm y.1 = Fintype.card F ^ (m - 1) * w} =
          Nat.card {x : C // blockWeight m n x.1 = w} := by
  have hinj := projExpandMap_injective F m n
  have hcardP : Nat.card (Projectivization F (Fin m → F)) = projSum (Fintype.card F) m := by
    rw [Projectivization.card_of_finrank F (Fin m → F) (Module.finrank_fin_fun (R := F) (n := m)),
      Nat.card_eq_fintype_card, projSum_def]
  have hlen : Nat.card (Projectivization F (Fin m → F) × Fin n) =
      n * projSum (Fintype.card F) m := by
    rw [Nat.card_prod, hcardP, Nat.card_eq_fintype_card, Fintype.card_fin, mul_comm]
  rw [projExpandCode_def]
  let hequiv := Submodule.equivMapOfInjective (projExpandMap F m n) hinj C
  have hequiv_val : ∀ x : C, (hequiv x).1 = projExpandMap F m n x.1 := fun _ ↦ rfl
  have hdim : Module.finrank F (C.map (projExpandMap F m n)) = Module.finrank F C :=
    hequiv.finrank_eq.symm
  refine ⟨hlen, hdim, fun hC ↦ ?_, fun w ↦ ?_⟩
  · dsimp only
    let _ : Fintype (Projectivization F (Fin m → F)) := Fintype.ofFinite _
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
    apply le_antisymm
    · obtain ⟨x, hx, y, hy, hxy, hdist⟩ :=
        exists_blockDist_eq_blockMinDist (C := (C : Set _)) ⟨z, hz, 0, C.zero_mem, hz0⟩
      rw [← hdist, ← hammingDist_projExpandMap]
      exact Set.hammingMinDist_le (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hy)
        (hinj.ne hxy)
    · obtain ⟨u, hu, v, hv, huv, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist
        (C := (C.map (projExpandMap F m n) : Set _))
        ⟨projExpandMap F m n z, Submodule.mem_map_of_mem hz, 0,
          (C.map (projExpandMap F m n)).zero_mem, by simpa using hinj.ne hz0⟩
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hu
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hv
      rw [← hdist, hammingDist_projExpandMap]
      exact Nat.mul_le_mul_left _ (blockMinDist_le hx hy (fun h ↦ huv (congrArg _ h)))
  · dsimp only
    let _ : Fintype (Projectivization F (Fin m → F)) := Fintype.ofFinite _
    have hpow_pos : 0 < Fintype.card F ^ (m - 1) := pow_pos Fintype.card_pos (m - 1)
    refine Nat.card_congr
      { toFun := fun y ↦ ⟨hequiv.symm y.1, ?_⟩
        invFun := fun x ↦ ⟨hequiv x.1, ?_⟩
        left_inv := fun y ↦ Subtype.ext (hequiv.apply_symm_apply y.1)
        right_inv := fun x ↦ Subtype.ext (hequiv.symm_apply_apply x.1) }
    · have hy : projExpandMap F m n (hequiv.symm y.1).1 = y.1.1 := by
        rw [← hequiv_val (hequiv.symm y.1), hequiv.apply_symm_apply]
      have hw := y.2; rw [← hy, hammingNorm_projExpandMap] at hw
      exact Nat.eq_of_mul_eq_mul_left hpow_pos hw
    · rw [hequiv_val, hammingNorm_projExpandMap, x.2]

/-- **Block-metric Griesmer bound** (Lemma 3): for finite field `F` of
cardinality `q`, `1 ≤ m`, and `C ≠ ⊥`,
`blockGriesmerBound q m (Module.finrank F C) (blockMinDist m n C) ≤ n * projSum q m`. -/
theorem blockGriesmerBound_le_mul_projSum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m n : ℕ} (hm : 1 ≤ m) {C : TauCeti.LinearCode F (Fin (m * n))} (hC : C ≠ ⊥) :
    blockGriesmerBound (Fintype.card F) m (Module.finrank F C)
        (blockMinDist m n (C : Set (Fin (m * n) → F))) ≤
      n * projSum (Fintype.card F) m := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | _
  · omega
  · let _ : Fintype (Projectivization F (Fin m → F)) := Fintype.ofFinite _
    have hinj := projExpandMap_injective F m n
    have hD_ne : projExpandCode C ≠ ⊥ := by
      intro hbot; apply hC; ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ C.zero_mem⟩
      have hmem : projExpandMap F m n x ∈ projExpandCode C := by
        rw [projExpandCode_def]; exact Submodule.mem_map_of_mem hx
      rw [hbot, Submodule.mem_bot] at hmem; exact hinj (by simpa using hmem)
    obtain ⟨hlen, hdim, hmin, _⟩ :=
      projExpandCode_parameters_and_weightDistribution (C := C)
    have hg := TauCeti.griesmerBound_le_card (C := projExpandCode C) hD_ne
    have hlen' := Nat.card_eq_fintype_card.symm.trans hlen
    rwa [hdim, hmin hC, ← blockGriesmerBound_eq_griesmerBound, hlen'] at hg

end ProjectiveExpansionAndGriesmer

/-! ### 3. $b$-symbol, classical repetition, Type-I Hamming, and $\mathbb{F}_{q^m}$ bridges -/

section StructuralBridges

/-- Under `toBlockArray`, the regular Type-I GRC encoding map with `TauCeti.cyclicShiftPerm n`
equals the $b$-symbol read vector `TauCeti.bSymbolRead b n v` (Section II, lines 289–290; Section
III.A, lines 465–466). -/
theorem toBlockArray_regularTypeIGRCMap_cyclicShiftPerm {F : Type*} [Semiring F] (b n : ℕ)
    (v : Fin n → F) :
    toBlockArray F b n (regularTypeIGRCMap F (TauCeti.cyclicShiftPerm n) b v) =
      TauCeti.bSymbolRead b n v := by
  ext i r
  simp [TauCeti.bSymbolRead_apply]

/-- Block weight of `regularTypeIGRCMap F (TauCeti.cyclicShiftPerm n) b v` equals the $b$-symbol
weight `TauCeti.bSymbolWeight b v`. -/
theorem blockWeight_regularTypeIGRCMap_cyclicShiftPerm {F : Type*} [Semiring F] [DecidableEq F]
    (b n : ℕ) (v : Fin n → F) :
    blockWeight b n (regularTypeIGRCMap F (TauCeti.cyclicShiftPerm n) b v) =
      TauCeti.bSymbolWeight b v := by
  rw [blockWeight_eq_hammingNorm_toBlockArray, toBlockArray_regularTypeIGRCMap_cyclicShiftPerm,
    TauCeti.bSymbolWeight_def]

/-- Block distance of `regularTypeIGRCMap F (TauCeti.cyclicShiftPerm n) b` equals `bSymbolDist`. -/
theorem blockDist_regularTypeIGRCMap_cyclicShiftPerm {F : Type*} [Semiring F] [DecidableEq F]
    (b n : ℕ) (u v : Fin n → F) :
    blockDist b n (regularTypeIGRCMap F (TauCeti.cyclicShiftPerm n) b u)
        (regularTypeIGRCMap F (TauCeti.cyclicShiftPerm n) b v) =
      TauCeti.bSymbolDist b u v := by
  rw [blockDist_eq_hammingDist_toBlockArray, toBlockArray_regularTypeIGRCMap_cyclicShiftPerm,
    toBlockArray_regularTypeIGRCMap_cyclicShiftPerm, TauCeti.bSymbolDist_def]

/-- **$b$-symbol to regular Type-I GRC equivalence**: for `1 ≤ b`, `regularTypeIGRC C
(TauCeti.cyclicShiftPerm n) b` has dimension `Module.finrank F C` and minimum block distance
`TauCeti.bSymbolMinDist b C`. -/
theorem regularTypeIGRC_cyclicShiftPerm_equiv_bSymbol {F : Type*} [Field F] [DecidableEq F]
    {b n : ℕ} (hb : 1 ≤ b) (C : TauCeti.LinearCode F (Fin n)) :
    Module.finrank F (regularTypeIGRC C (TauCeti.cyclicShiftPerm n) b) = Module.finrank F C ∧
      blockMinDist b n (regularTypeIGRC C (TauCeti.cyclicShiftPerm n) b : Set (Fin (b * n) → F)) =
        TauCeti.bSymbolMinDist b (C : Set (Fin n → F)) := by
  have hinj : Function.Injective (regularTypeIGRCMap F (TauCeti.cyclicShiftPerm n) b) := by
    intro x y hxy
    apply TauCeti.bSymbolRead_injective hb n F
    rw [← toBlockArray_regularTypeIGRCMap_cyclicShiftPerm,
      ← toBlockArray_regularTypeIGRCMap_cyclicShiftPerm, hxy]
  rw [regularTypeIGRC_def]
  refine ⟨(Submodule.equivMapOfInjective _ hinj C).finrank_eq.symm, ?_⟩
  rw [blockMinDist_def, TauCeti.bSymbolMinDist_def]; congr 1; ext d; constructor
  · rintro ⟨x', hx', y', hy', hxy', rfl⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hx'
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hy'
    exact ⟨x, hx, y, hy, fun h ↦ hxy' (congrArg _ h),
      (blockDist_regularTypeIGRCMap_cyclicShiftPerm b n x y).symm⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨_, Submodule.mem_map_of_mem hx, _, Submodule.mem_map_of_mem hy, hinj.ne hxy,
      blockDist_regularTypeIGRCMap_cyclicShiftPerm b n x y⟩

/-- **Classical repetition reduction** (Definition 1, line 430): when every `A r = 1`, the block
weight of `u ᵥ* typeIGRCGenMatrix G A` (`1 ≤ m`) equals `hammingNorm (u ᵥ* G)`, and the minimum
block distance equals `(G.generatedBy : Set _).hammingMinDist`. -/
theorem blockMinDist_typeIGRCCode_const_one {F : Type*} [Field F] [DecidableEq F] {k m n : ℕ}
    (hm : 1 ≤ m) (G : Matrix (Fin k) (Fin n) F) :
    blockMinDist m n
        (typeIGRCCode G (fun _ : Fin m ↦ (1 : Matrix (Fin n) (Fin n) F)) :
          Set (Fin (m * n) → F)) =
      (G.generatedBy : Set (Fin n → F)).hammingMinDist := by
  have hwt : ∀ u : Fin k → F,
      blockWeight m n
        (u ᵥ* typeIGRCGenMatrix G (fun _ : Fin m ↦ (1 : Matrix (Fin n) (Fin n) F))) =
        hammingNorm (u ᵥ* G) := by
    intro u; rw [blockWeight_def, hammingNorm]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hval : ∀ r : Fin m,
        (u ᵥ* typeIGRCGenMatrix G (fun _ : Fin m ↦ (1 : Matrix (Fin n) (Fin n) F)))
          (finProdFinEquiv (r, j)) = (u ᵥ* G) j := fun r ↦ by
      simp [Matrix.vecMul_apply, dotProduct]
    exact ⟨fun ⟨r, hr⟩ ↦ by rwa [hval r] at hr, fun hj ↦ ⟨⟨0, hm⟩, by rwa [hval ⟨0, hm⟩]⟩⟩
  rw [blockMinDist_def, Set.hammingMinDist_def]; congr 1; ext d; constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    obtain ⟨u, rfl⟩ := mem_typeIGRCCode.mp hx; obtain ⟨v, rfl⟩ := mem_typeIGRCCode.mp hy
    have huv : u ᵥ* G ≠ v ᵥ* G := fun h ↦ hxy (by
      have h0 : (u - v) ᵥ* G = 0 := by rw [Matrix.sub_vecMul, sub_eq_zero]; exact h
      have hbw := hwt (u - v); rw [h0, hammingNorm_zero, blockWeight_eq_zero_iff] at hbw
      rw [Matrix.sub_vecMul] at hbw; exact sub_eq_zero.mp hbw)
    refine ⟨u ᵥ* G, Matrix.mem_generatedBy_iff.mpr ⟨u, rfl⟩,
      v ᵥ* G, Matrix.mem_generatedBy_iff.mpr ⟨v, rfl⟩, huv, ?_⟩
    rw [blockDist_eq_blockWeight_sub, ← Matrix.sub_vecMul, hwt, Matrix.sub_vecMul,
      hammingDist_eq_hammingNorm_sub_pi]
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    obtain ⟨u, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
    obtain ⟨v, rfl⟩ := Matrix.mem_generatedBy_iff.mp hy
    refine ⟨u ᵥ* typeIGRCGenMatrix G _, mem_typeIGRCCode.mpr ⟨u, rfl⟩,
      v ᵥ* typeIGRCGenMatrix G _, mem_typeIGRCCode.mpr ⟨v, rfl⟩,
      fun h ↦ hxy (by
        have hbw := congrArg (blockWeight m n) (sub_eq_zero.mpr h)
        rw [← Matrix.sub_vecMul, hwt, blockWeight_zero, hammingNorm_eq_zero] at hbw
        rw [Matrix.sub_vecMul] at hbw; exact sub_eq_zero.mp hbw), ?_⟩
    rw [blockDist_eq_blockWeight_sub, ← Matrix.sub_vecMul, hwt, Matrix.sub_vecMul,
      hammingDist_eq_hammingNorm_sub_pi]

/-- **Type-I minimum Hamming distance** (Section III.A, line 468): because every `A r` is a
permutation matrix, `typeIGRCCode G A` (`1 ≤ m`) has minimum Hamming distance
`m * (G.generatedBy : Set _).hammingMinDist`. -/
theorem hammingMinDist_typeIGRCCode {F : Type*} [Field F] [DecidableEq F] {k m n : ℕ}
    (hm : 1 ≤ m) (G : Matrix (Fin k) (Fin n) F) {A : Fin m → Matrix (Fin n) (Fin n) F}
    (hA : ∀ r : Fin m, IsPermMatrix (A r)) :
    (typeIGRCCode G A : Set (Fin (m * n) → F)).hammingMinDist =
      m * (G.generatedBy : Set (Fin n → F)).hammingMinDist := by
  have hwt : ∀ u : Fin k → F,
      hammingNorm (u ᵥ* typeIGRCGenMatrix G A) = m * hammingNorm (u ᵥ* G) := by
    intro u
    have hsum : hammingNorm (u ᵥ* typeIGRCGenMatrix G A) =
        ∑ r : Fin m, hammingNorm ((u ᵥ* G) ᵥ* A r) := by
      rw [hammingNorm, Finset.card_filter, ← finProdFinEquiv.sum_comp]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hammingNorm, Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heq : (u ᵥ* typeIGRCGenMatrix G A) (finProdFinEquiv (r, j)) =
          ((u ᵥ* G) ᵥ* A r) j := by
        rw [Matrix.vecMul_vecMul]; simp [Matrix.vecMul_apply, dotProduct]
      rw [heq]
    have hperm : ∀ r : Fin m, hammingNorm ((u ᵥ* G) ᵥ* A r) = hammingNorm (u ᵥ* G) := by
      intro r; obtain ⟨σ, hσ⟩ := (isPermMatrix_def _).mp (hA r)
      rw [hσ, Matrix.vecMul_permMatrix, hammingNorm, hammingNorm]
      exact Finset.card_bij (fun j _ ↦ σ⁻¹ j)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h ↦ σ⁻¹.injective h)
        (fun j hj ↦ ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa using (Finset.mem_filter.mp hj).2⟩, σ.symm_apply_apply j⟩)
    rw [hsum]; simp_rw [hperm]; simp
  by_cases hG0 : G.generatedBy = ⊥
  · have hC0 : typeIGRCCode G A = ⊥ := by
      rw [eq_bot_iff]; rintro w hw; obtain ⟨u, rfl⟩ := mem_typeIGRCCode.mp hw
      have huG : u ᵥ* G = 0 := by
        have hm0 : u ᵥ* G ∈ G.generatedBy := Matrix.mem_generatedBy_iff.mpr ⟨u, rfl⟩
        rwa [hG0, Submodule.mem_bot] at hm0
      have h0 := hwt u; rw [huG, hammingNorm_zero, mul_zero, hammingNorm_eq_zero] at h0
      rw [Submodule.mem_bot]; exact h0
    rw [hG0, hC0]
    have hsub1 : ((⊥ : TauCeti.LinearCode F (Fin (m * n))) : Set (Fin (m * n) → F)).Subsingleton :=
      by rintro x (rfl : x = 0) y (rfl : y = 0); rfl
    have hsub2 : ((⊥ : TauCeti.LinearCode F (Fin n)) : Set (Fin n → F)).Subsingleton :=
      by rintro x (rfl : x = 0) y (rfl : y = 0); rfl
    rw [Set.hammingMinDist_eq_zero_of_subsingleton hsub1,
      Set.hammingMinDist_eq_zero_of_subsingleton hsub2, mul_zero]
  · obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hG0
    obtain ⟨uz, rfl⟩ := Matrix.mem_generatedBy_iff.mp hz
    have hwz0 : uz ᵥ* typeIGRCGenMatrix G A ≠ 0 := fun h0 ↦ by
      have hw := hwt uz; rw [h0, hammingNorm_zero] at hw
      have hz_pos : 0 < hammingNorm (uz ᵥ* G) := hammingNorm_pos_iff.mpr hz0
      have hm_mul : 0 < m * hammingNorm (uz ᵥ* G) := Nat.mul_pos hm hz_pos
      omega
    apply le_antisymm
    · obtain ⟨x, hx, y, hy, hxy, hdist⟩ :=
        Set.exists_hammingDist_eq_hammingMinDist (C := (G.generatedBy : Set _))
          ⟨uz ᵥ* G, hz, 0, G.generatedBy.zero_mem, hz0⟩
      obtain ⟨u, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
      obtain ⟨v, rfl⟩ := Matrix.mem_generatedBy_iff.mp hy
      rw [← hdist, hammingDist_eq_hammingNorm_sub_pi, ← Matrix.sub_vecMul, ← hwt, Matrix.sub_vecMul,
        ← hammingDist_eq_hammingNorm_sub_pi]
      exact Set.hammingMinDist_le (mem_typeIGRCCode.mpr ⟨u, rfl⟩) (mem_typeIGRCCode.mpr ⟨v, rfl⟩)
        (fun h ↦ hxy (by
          have hw := hwt (u - v); rw [Matrix.sub_vecMul, sub_eq_zero.mpr h, hammingNorm_zero] at hw
          have hm0 : hammingNorm ((u - v) ᵥ* G) = 0 :=
            (mul_eq_zero.mp hw.symm).resolve_left (Nat.ne_of_gt hm)
          rw [hammingNorm_eq_zero, Matrix.sub_vecMul] at hm0; exact sub_eq_zero.mp hm0))
    · obtain ⟨x', hx', y', hy', hxy', hdist⟩ :=
        Set.exists_hammingDist_eq_hammingMinDist (C := (typeIGRCCode G A : Set _))
          ⟨uz ᵥ* typeIGRCGenMatrix G A, mem_typeIGRCCode.mpr ⟨uz, rfl⟩,
            0, (typeIGRCCode G A).zero_mem, hwz0⟩
      obtain ⟨u, rfl⟩ := mem_typeIGRCCode.mp hx'
      obtain ⟨v, rfl⟩ := mem_typeIGRCCode.mp hy'
      rw [← hdist, hammingDist_eq_hammingNorm_sub_pi, ← Matrix.sub_vecMul, hwt, Matrix.sub_vecMul,
        ← hammingDist_eq_hammingNorm_sub_pi]
      exact Nat.mul_le_mul_left m (Set.hammingMinDist_le
        (Matrix.mem_generatedBy_iff.mpr ⟨u, rfl⟩) (Matrix.mem_generatedBy_iff.mpr ⟨v, rfl⟩)
        (fun h ↦ hxy' (by
          have hw := hwt (u - v)
          rw [Matrix.sub_vecMul G u v, h, sub_self, hammingNorm_zero, mul_zero,
            hammingNorm_eq_zero, Matrix.sub_vecMul] at hw
          exact sub_eq_zero.mp hw)))

/-- Linear equivalence expanding an extension-field word `Fin n → E` into `Fin (m * n) → F`
along an `F`-basis `b : Module.Basis (Fin m) F E` (Section II.A, line 328). -/
noncomputable def restrictExtensionFieldWord {F E : Type*} [Field F] [Field E] [Algebra F E]
    {m : ℕ} (b : Module.Basis (Fin m) F E) (n : ℕ) :
    (Fin n → E) ≃ₗ[F] (Fin (m * n) → F) where
  toFun c idx := let p := finProdFinEquiv.symm idx; b.equivFun (c p.2) p.1
  invFun v i := b.equivFun.symm fun r ↦ v (finProdFinEquiv (r, i))
  left_inv c := by
    ext i; dsimp only; simp only [Equiv.symm_apply_apply]
    exact b.equivFun.symm_apply_apply (c i)
  right_inv v := by
    ext idx; rcases hpi : finProdFinEquiv.symm idx with ⟨r, i⟩
    rw [eq_finProdFinEquiv_of_symm_eq hpi]; dsimp only; rw [Equiv.symm_apply_apply]
    exact congrFun (b.equivFun.apply_symm_apply _) r
  map_add' x y := by ext idx; simp
  map_smul' a x := by ext idx; simp

/-- Evaluation of `restrictExtensionFieldWord` at `finProdFinEquiv (r, i)`. -/
@[simp, grind =] theorem restrictExtensionFieldWord_apply {F E : Type*} [Field F] [Field E]
    [Algebra F E] {m : ℕ} (b : Module.Basis (Fin m) F E) (n : ℕ)
    (c : Fin n → E) (r : Fin m) (i : Fin n) :
    restrictExtensionFieldWord b n c (finProdFinEquiv (r, i)) = b.equivFun (c i) r := by
  change (let p := finProdFinEquiv.symm (finProdFinEquiv (r, i)); b.equivFun (c p.2) p.1) =
    b.equivFun (c i) r
  rw [Equiv.symm_apply_apply]

/-- Restriction of an $E$-linear code `C : TauCeti.LinearCode E (Fin n)` along `b : Module.Basis
(Fin m) F E` to an `F`-linear block metric code in `Fin (m * n) → F` (Section II.A, line 328). -/
noncomputable def restrictExtensionFieldCode {F E : Type*} [Field F] [Field E] [Algebra F E]
    {m n : ℕ} (b : Module.Basis (Fin m) F E) (C : TauCeti.LinearCode E (Fin n)) :
    TauCeti.LinearCode F (Fin (m * n)) :=
  (C.restrictScalars F).map (restrictExtensionFieldWord b n).toLinearMap

/-- Definitional expansion of `restrictExtensionFieldCode`. -/
theorem restrictExtensionFieldCode_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    {m n : ℕ} (b : Module.Basis (Fin m) F E) (C : TauCeti.LinearCode E (Fin n)) :
    restrictExtensionFieldCode b C =
      (C.restrictScalars F).map (restrictExtensionFieldWord b n).toLinearMap := by rfl

/-- **Extension-field restriction theorem** (Section II.A, line 328): an $[n, k_l, d_l]_{q^m}$
linear code `C` over `E` restricts along `b : Module.Basis (Fin m) F E` to an
$[(n, m), m \cdot k_l, d_l]_q$ linear block metric code over `F`. -/
theorem restrictExtensionFieldCode_parameters {F E : Type*} [Field F] [Field E] [Algebra F E]
    [DecidableEq F] [DecidableEq E] {m n : ℕ} (b : Module.Basis (Fin m) F E)
    (C : TauCeti.LinearCode E (Fin n)) :
    Module.finrank F (restrictExtensionFieldCode b C) = m * Module.finrank E C ∧
      blockMinDist m n (restrictExtensionFieldCode b C : Set (Fin (m * n) → F)) =
        (C : Set (Fin n → E)).hammingMinDist := by
  have : Module.Finite F E := Module.Finite.of_basis b
  have hfinE : Module.finrank F E = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  rw [restrictExtensionFieldCode_def]
  have hdim : Module.finrank F ((C.restrictScalars F).map
      (restrictExtensionFieldWord b n).toLinearMap) = m * Module.finrank E C := by
    rw [LinearEquiv.finrank_map_eq]
    have hmul := Module.finrank_mul_finrank F E C
    have hrs : Module.finrank F (C.restrictScalars F) = Module.finrank F C := rfl
    rw [hrs, ← hmul, hfinE]
  have hdist : ∀ x y : Fin n → E,
      blockDist m n ((restrictExtensionFieldWord b n).toLinearMap x)
        ((restrictExtensionFieldWord b n).toLinearMap y) = hammingDist x y := by
    intro x y; rw [blockDist_def, hammingDist]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearEquiv.coe_coe,
      restrictExtensionFieldWord_apply]
    refine ⟨fun ⟨r, hr⟩ hxy ↦ hr (by rw [hxy]), fun hxy ↦ ?_⟩
    by_contra hall; push Not at hall; apply hxy; apply b.equivFun.injective; ext r
    exact hall r
  refine ⟨hdim, ?_⟩
  rw [blockMinDist_def, Set.hammingMinDist_def]; congr 1; ext d; constructor
  · rintro ⟨x', hx', y', hy', hxy', rfl⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hx'
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hy'
    exact ⟨x, hx, y, hy, fun h ↦ hxy' (congrArg _ h), (hdist x y).symm⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨_, Submodule.mem_map_of_mem hx, _, Submodule.mem_map_of_mem hy,
      (restrictExtensionFieldWord b n).injective.ne hxy, hdist x y⟩

end StructuralBridges

end Papers.arxiv_2511_15207

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkata Gandikota, Elena Grigorescu, Vatsal
   Jha, S. Venkitesh, "Noisy-Syndrome Decoding of Hypergraph Product Codes", arXiv:2510.07602,
   https://arxiv.org/abs/2510.07602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07602.FRSSyndromeDecoding
public import Papers.arxiv_2510_07602.NonNoisySetting
public import TauCeti.InformationTheory.Coding.Reindex

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2: Polynomial Code Instantiations (Corollaries 4.3 and 4.5)

This module formalizes Section 4.2 of *Noisy-Syndrome Decoding of Hypergraph Product Codes*
(`arXiv:2510.07602`), combining Theorem 4.2 (`NonNoisySetting`) with the exact Reed–Solomon,
dual Reed–Solomon, and Folded Reed–Solomon syndrome decoders (`FRSSyndromeDecoding`):
* `splitEquiv`: canonical unpermuted splitting `Fin (m - k) ⊕ Fin k ≃ Fin m`.
* `exists_sysParityCheck_reedSolomonCode`: unconditional existence of a systematic parity-check
  matrix `[I_{m-k} | P]` for any Reed–Solomon code `RS_q(α; m; k)` (`k ≤ m`) without column
  permutation, via the MDS information-set property on the last `k` coordinates.
* **Corollary 4.3 (`\label{cor:RS}`, `cor_RS` and `cor_RS_asymptotic`)**:
  for a primitive `n`-th root of unity `γ` in a characteristic-`2` field `F` (`n` is automatically
  odd, so `k ≠ n / 2` always holds), `HGP(H', H')` built from `H = [I_{n-k} | P]` of
  `RS_q(γ; n; k)` has `2 n²` physical qubits, logical dimension `≥ 2 (n - 2 k)²` (`≥ 2`, and
  `Θ(n²)` when `|n - 2k| ≥ c₂ n`), quantum distance `≥ min (n - k + 1) (k + 1)`, and exact
  noisy-syndrome decoding (`rsHGPDecodeX`, `rsHGPDecodeZ`) from
  `hammingNorm x + hammingNorm y + hammingNorm ê ≤ min ((n - k) / 2) (k / 2)` errors.
* **Corollary 4.5 (`\label{cor:FRS}`, `cor_FRS`)**:
  for `FRS_q^{(s)}(γ; sn; k)` over a characteristic-`2` field `F`, using the exact equivalence
  between unfolded FRS codes and `RS_q(γ; sn; k)`, `HGP(H', H')` achieves the exact parameters
  `[[2(sn)², ≥ 2(sn - 2k)², ≥ min (sn - k + 1) (k + 1)]]` and exact noisy-syndrome decoding up
  to `min ((sn - k) / 2) (k / 2)` errors (covering `min (s · ⌊(n - ⌊(k-1)/s⌋ - 1) / 2⌋) (k / 2)`).
* Concrete characteristic-`2` non-vacuity witnesses on `GaloisField 2 3` (`GF(8)`, `n = 7, k = 3`)
  and `GaloisField 2 4` (`GF(16)`, `s = 3, n = 5, k = 5`).
-/

public section

noncomputable section

open Matrix

namespace Papers.arxiv_2510_07602

/-! ### 1. Unpermuted systematic parity-check matrix `[I | P]` for Reed–Solomon codes -/

section SystematicRS

/-- Canonical unpermuted splitting `Fin (m - k) ⊕ Fin k ≃ Fin m` sending `.inl i ↦ i` and
`.inr j ↦ (m - k) + j`. -/
def splitEquiv (m k : ℕ) (hk : k ≤ m) : Fin (m - k) ⊕ Fin k ≃ Fin m where
  toFun
    | .inl i => ⟨i.1, by omega⟩
    | .inr j => ⟨(m - k) + j.1, by omega⟩
  invFun t :=
    if h : t.1 < m - k then .inl ⟨t.1, h⟩ else .inr ⟨t.1 - (m - k), by omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.2]
    | inr j =>
      have h : ¬ ((m - k) + j.1 < m - k) := by omega
      simp [h]
  right_inv t := by
    by_cases h : t.1 < m - k
    · simp [h]
    · simp only [h, ↓reduceDIte]
      ext; dsimp only; omega

/-- `TauCeti.reindex` preserves `Submodule.euclideanDual` along any bijection. -/
theorem euclideanDual_reindex {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ]
    (C : TauCeti.LinearCode F ι) (e : κ ≃ ι) :
    (TauCeti.reindex C e).euclideanDual = TauCeti.reindex C.euclideanDual e := by
  ext x
  rw [Submodule.mem_euclideanDual, TauCeti.mem_reindex]
  constructor
  · intro hx
    refine ⟨x ∘ e.symm, ?_, fun j ↦ by simp⟩
    rw [Submodule.mem_euclideanDual]
    intro c hc
    have hc' : c ∘ e ∈ TauCeti.reindex C e := TauCeti.mem_reindex.mpr ⟨c, hc, fun _ ↦ rfl⟩
    have hdot := hx (c ∘ e) hc'
    have heq : c ⬝ᵥ (x ∘ e.symm) = (c ∘ e) ⬝ᵥ x := by
      simp only [dotProduct, Function.comp_apply]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun t _ ↦ by simp
    rw [heq]
    exact hdot
  · rintro ⟨y, hy, hye⟩ u hu
    obtain ⟨c, hc, hce⟩ := TauCeti.mem_reindex.mp hu
    have hdot : u ⬝ᵥ x = c ⬝ᵥ y := by
      simp only [dotProduct]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun t _ ↦ by rw [hce t, hye t]
    rw [hdot]
    exact Submodule.mem_euclideanDual.mp hy c hc

/-- `TauCeti.reindex` preserves `hammingMinDist` along any bijection. -/
theorem hammingMinDist_reindex {F ι κ : Type*} [Field F] [DecidableEq F] [Fintype ι] [Fintype κ]
    (C : TauCeti.LinearCode F ι) (e : κ ≃ ι) :
    (TauCeti.reindex C e : Set (κ → F)).hammingMinDist =
      (C : Set (ι → F)).hammingMinDist := by
  have hdist_eq : ∀ u v : ι → F,
      hammingDist (fun t ↦ u (e t)) (fun t ↦ v (e t)) = hammingDist u v := fun u v ↦ by
    simp only [hammingDist, Finset.card_filter]
    exact Equiv.sum_comp e (fun a ↦ if u a ≠ v a then 1 else 0)
  by_cases hC : (C : Set (ι → F)).Nontrivial
  · have hCe : (TauCeti.reindex C e : Set (κ → F)).Nontrivial := by
      obtain ⟨u, hu, v, hv, huv⟩ := hC
      exact ⟨fun t ↦ u (e t), TauCeti.mem_reindex.mpr ⟨u, hu, fun _ ↦ rfl⟩,
        fun t ↦ v (e t), TauCeti.mem_reindex.mpr ⟨v, hv, fun _ ↦ rfl⟩,
        fun h ↦ huv (funext fun a ↦ by simpa using congrFun h (e.symm a))⟩
    apply le_antisymm
    · obtain ⟨u, hu, v, hv, huv, hduv⟩ := Set.exists_hammingDist_eq_hammingMinDist hC
      have hle := Set.hammingMinDist_le (C := (TauCeti.reindex C e : Set (κ → F)))
        (TauCeti.mem_reindex.mpr ⟨u, hu, fun _ ↦ rfl⟩)
        (TauCeti.mem_reindex.mpr ⟨v, hv, fun _ ↦ rfl⟩)
        (fun h ↦ huv (funext fun a ↦ by simpa using congrFun h (e.symm a)))
      rw [hdist_eq, hduv] at hle
      exact hle
    · rw [Set.le_hammingMinDist_iff hCe]
      intro x hx y hy hxy
      obtain ⟨u, hu, hxu⟩ := TauCeti.mem_reindex.mp hx
      obtain ⟨v, hv, hyv⟩ := TauCeti.mem_reindex.mp hy
      have hx_eq : x = fun t ↦ u (e t) := funext fun t ↦ (hxu t).symm
      have hy_eq : y = fun t ↦ v (e t) := funext fun t ↦ (hyv t).symm
      have huv : u ≠ v := fun h ↦ hxy (by rw [hx_eq, hy_eq, h])
      rw [hx_eq, hy_eq, hdist_eq]
      exact Set.hammingMinDist_le hu hv huv
  · have hsub1 : (C : Set (ι → F)).Subsingleton := Set.not_nontrivial_iff.mp hC
    have hsub2 : (TauCeti.reindex C e : Set (κ → F)).Subsingleton := by
      intro x hx y hy
      obtain ⟨u, hu, hxu⟩ := TauCeti.mem_reindex.mp hx
      obtain ⟨v, hv, hyv⟩ := TauCeti.mem_reindex.mp hy
      have huv : u = v := hsub1 hu hv
      ext t; rw [← hxu t, ← hyv t, huv]
    rw [Set.hammingMinDist_eq_zero_of_subsingleton hsub1,
      Set.hammingMinDist_eq_zero_of_subsingleton hsub2]

/-- **Unpermuted systematic parity-check existence for Reed–Solomon codes**:
for any injective evaluation tuple `α : Fin m → F` and `k ≤ m`, there exists a matrix
`P : Matrix (Fin (m - k)) (Fin k) F` such that `sysParityCheck P = [I_{m-k} | P]` checks
`TauCeti.reindex (TauCeti.reedSolomonCode α k) (splitEquiv m k hk)`. -/
theorem exists_sysParityCheck_reedSolomonCode {F : Type*} [Field F] {m k : ℕ}
    {α : Fin m → F} (hα : Function.Injective α) (hk : k ≤ m) :
    ∃ P : Matrix (Fin (m - k)) (Fin k) F,
      (sysParityCheck P).checkedBy =
        TauCeti.reindex (TauCeti.reedSolomonCode α k) (splitEquiv m k hk) := by
  let e := splitEquiv m k hk
  let π : TauCeti.reedSolomonCode α k →ₗ[F] (Fin k → F) :=
    { toFun := fun c j ↦ c.1 (e (.inr j))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hπ_inj : Function.Injective π := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨f, hf, hfev⟩ := TauCeti.mem_reedSolomonCode.mp c.2
    have hβ_inj : Function.Injective (fun j : Fin k ↦ α (e (.inr j))) :=
      hα.comp (e.injective.comp Sum.inr_injective)
    have hev0 : TauCeti.grsEvalLinearMap (fun j : Fin k ↦ α (e (.inr j))) 1 k ⟨f, hf⟩ = 0 := by
      ext j
      simp only [TauCeti.grsEvalLinearMap_apply, Pi.one_apply, Units.val_one, one_mul,
        Pi.zero_apply]
      rw [hfev (e (.inr j))]
      exact congrFun hc j
    have hf0 : (⟨f, hf⟩ : Polynomial.degreeLT F k) = 0 :=
      (TauCeti.injective_grsEvalLinearMap hβ_inj 1 (by simp : k ≤ Fintype.card (Fin k)))
        (by simpa using hev0)
    have hf_eq : f = 0 := congrArg Subtype.val hf0
    ext t
    rw [← hfev t, hf_eq]
    simp
  have hdim_eq : Module.finrank F (TauCeti.reedSolomonCode α k) =
      Module.finrank F (Fin k → F) := by
    rw [TauCeti.finrank_reedSolomonCode hα (by simpa using hk),
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hπ_bij : Function.Bijective π :=
    ⟨hπ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hπ_inj⟩
  let eqv : TauCeti.reedSolomonCode α k ≃ₗ[F] (Fin k → F) := LinearEquiv.ofBijective π hπ_bij
  let enc : (Fin k → F) →ₗ[F] (Fin m → F) :=
    (TauCeti.reedSolomonCode α k).subtype.comp eqv.symm.toLinearMap
  have henc_mem : ∀ v : Fin k → F, enc v ∈ TauCeti.reedSolomonCode α k := fun v ↦ (eqv.symm v).2
  have henc_inr : ∀ (v : Fin k → F) (j : Fin k), enc v (e (.inr j)) = v j := fun v j ↦ by
    have h := congrFun (eqv.apply_symm_apply v) j
    exact h
  let P : Matrix (Fin (m - k)) (Fin k) F :=
    Matrix.of fun i j ↦ -(enc (Pi.single j 1) (e (.inl i)))
  have henc_inl : ∀ (v : Fin k → F) (i : Fin (m - k)),
      enc v (e (.inl i)) = -(P *ᵥ v) i := by
    intro v i
    have hv : v = ∑ j : Fin k, v j • Pi.single j (1 : F) := by
      ext j'; simp [Finset.sum_apply, Pi.single_apply]
    have h1 : enc v = ∑ j : Fin k, v j • enc (Pi.single j 1) := by
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ map_smul enc (v j) (Pi.single j 1)
    rw [h1]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, P,
      Matrix.of_apply, neg_mul, Finset.sum_neg_distrib, neg_neg]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  refine ⟨P, ?_⟩
  ext x
  rw [Matrix.mem_checkedBy_iff, TauCeti.mem_reindex]
  constructor
  · intro hx
    rw [← Sum.elim_comp_inl_inr x, sysParityCheck_mulVec] at hx
    let v : Fin k → F := fun j ↦ x (.inr j)
    refine ⟨enc v, henc_mem v, fun t ↦ ?_⟩
    cases t with
    | inl i =>
      have hi : x (.inl i) + (P *ᵥ v) i = 0 := congrFun hx i
      rw [henc_inl v i]
      exact (eq_neg_of_add_eq_zero_left hi).symm
    | inr j => exact henc_inr v j
  · rintro ⟨c, hc, hce⟩
    have hc_eq : c = enc (fun j ↦ x (.inr j)) := by
      have hsub : (⟨c, hc⟩ : TauCeti.reedSolomonCode α k) = eqv.symm (fun j ↦ x (.inr j)) := by
        apply eqv.injective
        ext j
        simpa [eqv, π] using hce (.inr j)
      exact congrArg Subtype.val hsub
    rw [← Sum.elim_comp_inl_inr x, sysParityCheck_mulVec]
    ext i
    have hi : x (.inl i) = enc (fun j ↦ x (.inr j)) (e (.inl i)) := by
      rw [← hc_eq, hce (.inl i)]
    change x (.inl i) + (P *ᵥ fun j ↦ x (.inr j)) i = 0
    rw [hi, henc_inl]
    ring

end SystematicRS

/-! ### 2. Corollary 4.3: Reed–Solomon HGP instantiation -/

section CorRS

/-- Reindexed syndrome decoder `D_C` for `sysParityCheck P` when `ker([I | P]) = reindex RS e`. -/
def rsSysDecode {F : Type*} [Field F] [DecidableEq F] {m k : ℕ} (γ : F) (hk : k ≤ m)
    (P : Matrix (Fin (m - k)) (Fin k) F) (s : Fin (m - k) → F) : Fin (m - k) ⊕ Fin k → F :=
  let e := splitEquiv m k hk
  let H : Matrix (Fin (m - k)) (Fin m) F := (sysParityCheck P).submatrix id e.symm
  fun t ↦ rsMatrixSyndromeDecode γ m k H s (e t)

/-- Reindexed syndrome decoder `D_{C⊥}` for `sysDualParityCheck P` when
`ker([I | P]) = reindex RS e`. -/
def rsDualSysDecode {F : Type*} [Field F] [DecidableEq F] {m k : ℕ} (γ : F) (hk : k ≤ m)
    (P : Matrix (Fin (m - k)) (Fin k) F) (s : Fin k → F) : Fin (m - k) ⊕ Fin k → F :=
  let e := splitEquiv m k hk
  let H : Matrix (Fin k) (Fin m) F := (sysDualParityCheck P).submatrix id e.symm
  fun t ↦ rsDualMatrixSyndromeDecode γ m k H s (e t)

/-- `rsSysDecode` is an exact noiseless syndrome decoder for `sysParityCheck P` up to
`(m - k) / 2` errors. -/
theorem isSyndromeDecoder_rsSysDecode {F : Type*} [Field F] [DecidableEq F] {γ : F} {m k : ℕ}
    (hγ : IsPrimitiveRoot γ m) (hm : (m : F) ≠ 0) (hk : k ≤ m)
    {P : Matrix (Fin (m - k)) (Fin k) F}
    (hsys : (sysParityCheck P).checkedBy =
      TauCeti.reindex (TauCeti.reedSolomonCode (fun t : Fin m ↦ γ ^ (t : ℕ)) k)
        (splitEquiv m k hk)) :
    IsSyndromeDecoder (sysParityCheck P) ((m - k) / 2) (rsSysDecode γ hk P) := by
  let e := splitEquiv m k hk
  let H : Matrix (Fin (m - k)) (Fin m) F := (sysParityCheck P).submatrix id e.symm
  have hH_mul : ∀ x : Fin (m - k) ⊕ Fin k → F, H *ᵥ (x ∘ e.symm) = sysParityCheck P *ᵥ x := by
    intro x; ext i
    simp only [H, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun t _ ↦ by simp
  have hH_ker : H.checkedBy = TauCeti.reedSolomonCode (fun t : Fin m ↦ γ ^ (t : ℕ)) k := by
    ext v
    have hv_eq : v = (v ∘ e) ∘ e.symm := by ext a; simp
    rw [Matrix.mem_checkedBy_iff]
    conv_lhs => rw [hv_eq]
    rw [hH_mul (v ∘ e), ← Matrix.mem_checkedBy_iff, hsys, TauCeti.mem_reindex]
    constructor
    · rintro ⟨c, hc, hce⟩
      have : v = c := funext fun a ↦ by simpa [e] using (hce (e.symm a)).symm
      rwa [this]
    · intro hv; exact ⟨v, hv, fun _ ↦ rfl⟩
  have hdec := isSyndromeDecoder_rsMatrixSyndromeDecode hγ hm hk hH_ker
  intro x hx
  have hwt : hammingNorm (x ∘ e.symm) ≤ (m - k) / 2 := by
    have heq : hammingNorm (x ∘ e.symm) = hammingNorm x := by
      simp only [hammingNorm, Finset.card_filter, Function.comp_apply]
      exact Equiv.sum_comp e.symm (fun a ↦ if x a ≠ 0 then 1 else 0)
    omega
  ext t
  dsimp only [rsSysDecode]
  rw [← hH_mul x, hdec (x ∘ e.symm) hwt]
  simp [e]

/-- `rsDualSysDecode` is an exact noiseless syndrome decoder for `sysDualParityCheck P` up to
`k / 2` errors. -/
theorem isSyndromeDecoder_rsDualSysDecode {F : Type*} [Field F] [CharP F 2] [DecidableEq F]
    {γ : F} {m k : ℕ} (hγ : IsPrimitiveRoot γ m) (hm : (m : F) ≠ 0) (hk : k ≤ m)
    {P : Matrix (Fin (m - k)) (Fin k) F}
    (hsys : (sysParityCheck P).checkedBy =
      TauCeti.reindex (TauCeti.reedSolomonCode (fun t : Fin m ↦ γ ^ (t : ℕ)) k)
        (splitEquiv m k hk)) :
    IsSyndromeDecoder (sysDualParityCheck P) (k / 2) (rsDualSysDecode γ hk P) := by
  let e := splitEquiv m k hk
  let H : Matrix (Fin k) (Fin m) F := (sysDualParityCheck P).submatrix id e.symm
  have hdual_sys : (sysDualParityCheck P).checkedBy =
      TauCeti.reindex
        (TauCeti.reedSolomonCode (fun t : Fin m ↦ γ ^ (t : ℕ)) k).euclideanDual e := by
    rw [checkedBy_sysDualParityCheck_eq_euclideanDual, hsys, euclideanDual_reindex]
  have hH_mul : ∀ x : Fin (m - k) ⊕ Fin k → F, H *ᵥ (x ∘ e.symm) = sysDualParityCheck P *ᵥ x := by
    intro x; ext i
    simp only [H, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun t _ ↦ by simp
  have hH_ker : H.checkedBy =
      (TauCeti.reedSolomonCode (fun t : Fin m ↦ γ ^ (t : ℕ)) k).euclideanDual := by
    ext v
    have hv_eq : v = (v ∘ e) ∘ e.symm := by ext a; simp
    rw [Matrix.mem_checkedBy_iff]
    conv_lhs => rw [hv_eq]
    rw [hH_mul (v ∘ e), ← Matrix.mem_checkedBy_iff, hdual_sys, TauCeti.mem_reindex]
    constructor
    · rintro ⟨c, hc, hce⟩
      have : v = c := funext fun a ↦ by simpa using (hce (e.symm a)).symm
      rwa [this]
    · intro hv; exact ⟨v, hv, fun _ ↦ rfl⟩
  have hdec := isSyndromeDecoder_rsDualMatrixSyndromeDecode hγ hm hk hH_ker
  intro x hx
  have hwt : hammingNorm (x ∘ e.symm) ≤ k / 2 := by
    have heq : hammingNorm (x ∘ e.symm) = hammingNorm x := by
      simp only [hammingNorm, Finset.card_filter, Function.comp_apply]
      exact Equiv.sum_comp e.symm (fun a ↦ if x a ≠ 0 then 1 else 0)
    omega
  ext t
  dsimp only [rsDualSysDecode]
  rw [← hH_mul x, hdec (x ∘ e.symm) hwt]
  simp [e]

/-- Exact noisy-syndrome `X`-decoder for `HGP(H', H')` instantiated with `RS_q(γ; m; k)`. -/
def rsHGPDecodeX {F : Type*} [Field F] [DecidableEq F] {m k : ℕ} (γ : F) (hk : k ≤ m)
    (P : Matrix (Fin (m - k)) (Fin k) F)
    (s_obs : (Fin (m - k) ⊕ Fin k) × (Fin (m - k) ⊕ Fin k) → F) :
    ((Fin (m - k) ⊕ Fin k) × (Fin (m - k) ⊕ Fin k) → F) ×
    ((Fin (m - k) ⊕ Fin k) × (Fin (m - k) ⊕ Fin k) → F) ×
    ((Fin (m - k) ⊕ Fin k) × (Fin (m - k) ⊕ Fin k) → F) :=
  hgpNonNoisyDecodeX (rsSysDecode γ hk P) (rsDualSysDecode γ hk P) s_obs

/-- Exact noisy-syndrome `Z`-decoder for `HGP(H', H')` instantiated with `RS_q(γ; m; k)`. -/
def rsHGPDecodeZ {F : Type*} [Field F] [DecidableEq F] {m k : ℕ} (γ : F) (hk : k ≤ m)
    (P : Matrix (Fin (m - k)) (Fin k) F)
    (s_obs : (Fin (m - k) ⊕ Fin k) × (Fin (m - k) ⊕ Fin k) → F) :
    ((Fin (m - k) ⊕ Fin k) × (Fin (m - k) ⊕ Fin k) → F) ×
    ((Fin (m - k) ⊕ Fin k) × (Fin (m - k) ⊕ Fin k) → F) ×
    ((Fin (m - k) ⊕ Fin k) × (Fin (m - k) ⊕ Fin k) → F) :=
  hgpNonNoisyDecodeZ (rsSysDecode γ hk P) (rsDualSysDecode γ hk P) s_obs

/-- **Corollary 4.3**:
for any characteristic-`2` field `F`, `1 ≤ k < n`, primitive `n`-th root of unity `γ ∈ F`, and
systematic parity-check matrix `[I_{n-k} | P]` of `RS_q(γ; n; k)` (which always exists by
`exists_sysParityCheck_reedSolomonCode`), the HGP code `Q = HGP(H', H')` with
`H' = [[0, P], [Pᵀ, 0]]` satisfies:
1. Physical length `2 n²`;
2. Logical dimension `2 ((n - k) - k)² ≤ Q.logicalDim` (automatically `≥ 2` since `n` is odd);
3. Quantum minimum distance `min (n - k + 1) (k + 1) ≤ Q.minDistance`;
4. Exact noisy-syndrome `X`- and `Z`-decoding via `rsHGPDecodeX` and `rsHGPDecodeZ` for every
   `(x, y, ê)` with `hammingNorm x + hammingNorm y + hammingNorm ê ≤ min ((n - k) / 2) (k / 2)`.
-/
theorem cor_RS {F : Type*} [Field F] [CharP F 2] [DecidableEq F]
    {γ : F} {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (hγ : IsPrimitiveRoot γ n) {P : Matrix (Fin (n - k)) (Fin k) F}
    (hsys : (sysParityCheck P).checkedBy =
      TauCeti.reindex (TauCeti.reedSolomonCode (fun t : Fin n ↦ γ ^ (t : ℕ)) k)
        (splitEquiv n k hkn.le)) :
    let H' := nonNoisyHPrime P
    let Q := hgpCSS H' H'
    Fintype.card (((Fin (n - k) ⊕ Fin k) × (Fin (n - k) ⊕ Fin k)) ⊕
        ((Fin (n - k) ⊕ Fin k) × (Fin (n - k) ⊕ Fin k))) = 2 * n ^ 2 ∧
      2 * ((n - k : ℤ) - (k : ℤ)) ^ 2 ≤ (Q.logicalDim : ℤ) ∧
      2 ≤ Q.logicalDim ∧
      min (n - k + 1) (k + 1) ≤ Q.minDistance ∧
      (∀ (x y ehat : (Fin (n - k) ⊕ Fin k) × (Fin (n - k) ⊕ Fin k) → F),
        hammingNorm x + hammingNorm y + hammingNorm ehat ≤ min ((n - k) / 2) (k / 2) →
          rsHGPDecodeX γ hkn.le P (hgpHX H' H' *ᵥ Sum.elim x y + ehat) = (x, y, ehat)) ∧
      (∀ (x y ehat : (Fin (n - k) ⊕ Fin k) × (Fin (n - k) ⊕ Fin k) → F),
        hammingNorm x + hammingNorm y + hammingNorm ehat ≤ min ((n - k) / 2) (k / 2) →
          rsHGPDecodeZ γ hkn.le P (hgpHZ H' H' *ᵥ Sum.elim x y + ehat) = (x, y, ehat)) := by
  have hn_pos : 0 < n := by omega
  have hodd : Odd n := odd_of_isPrimitiveRoot_charTwo hn_pos hγ
  have hne : Fintype.card (Fin (n - k)) ≠ Fintype.card (Fin k) := by
    simp only [Fintype.card_fin]
    obtain ⟨q, rfl⟩ := hodd
    omega
  have hm_ne : (n : F) ≠ 0 := by
    rw [natCast_eq_one_of_isPrimitiveRoot_charTwo hn_pos hγ]
    exact one_ne_zero
  obtain ⟨hlen, _, hdim_z, hdist⟩ := thm_main_formal_nonnoisy_params P hne
  have hlen' : Fintype.card (((Fin (n - k) ⊕ Fin k) × (Fin (n - k) ⊕ Fin k)) ⊕
      ((Fin (n - k) ⊕ Fin k) × (Fin (n - k) ⊕ Fin k))) = 2 * n ^ 2 := by
    rw [hlen, Fintype.card_fin, Fintype.card_fin, Nat.sub_add_cancel hkn.le]
  have hdim_z' : 2 * ((n - k : ℤ) - (k : ℤ)) ^ 2 ≤
      ((hgpCSS (nonNoisyHPrime P) (nonNoisyHPrime P)).logicalDim : ℤ) := by
    simpa only [Fintype.card_fin, Nat.cast_sub hkn.le] using hdim_z
  have hdim_ge2 : 2 ≤ (hgpCSS (nonNoisyHPrime P) (nonNoisyHPrime P)).logicalDim := by
    have hne_z : ((n - k : ℤ) - (k : ℤ)) ≠ 0 := by
      obtain ⟨q, rfl⟩ := hodd
      omega
    have hsq : 1 ≤ ((n - k : ℤ) - (k : ℤ)) ^ 2 := by
      rcases lt_or_gt_of_ne hne_z with hlt | hgt <;> nlinarith
    omega
  have hinj := injective_pow_fin_of_isPrimitiveRoot hγ
  have hdC : ((sysParityCheck P).checkedBy :
      Set (Fin (n - k) ⊕ Fin k → F)).hammingMinDist = n - k + 1 := by
    rw [hsys, hammingMinDist_reindex,
      TauCeti.hammingMinDist_reedSolomonCode hinj hk1 (by simpa using hkn.le), Fintype.card_fin]
  have hdCd : ((sysParityCheck P).checkedBy.euclideanDual :
      Set (Fin (n - k) ⊕ Fin k → F)).hammingMinDist = k + 1 := by
    rw [hsys, euclideanDual_reindex, hammingMinDist_reindex,
      TauCeti.euclideanDual_reedSolomonCode hinj (by simpa using hkn.le), Fintype.card_fin,
      TauCeti.hammingMinDist_grsCode hinj _ (by omega : 1 ≤ n - k) (by simp), Fintype.card_fin,
      Nat.sub_sub_self hkn.le]
  have hdist' : min (n - k + 1) (k + 1) ≤
      (hgpCSS (nonNoisyHPrime P) (nonNoisyHPrime P)).minDistance := by
    rwa [hdC, hdCd] at hdist
  have hDC := isSyndromeDecoder_rsSysDecode hγ hm_ne hkn.le hsys
  have hDCd := isSyndromeDecoder_rsDualSysDecode hγ hm_ne hkn.le hsys
  refine ⟨hlen', hdim_z', hdim_ge2, hdist',
    fun x y ehat hwt ↦ thm_main_formal_nonnoisy_decodeX P hDC hDCd x y ehat hwt,
    fun x y ehat hwt ↦ thm_main_formal_nonnoisy_decodeZ P hDC hDCd x y ehat hwt⟩

/-- Constant-rate quantitative corollary of `cor_RS`: when `k = Θ(n)` stays bounded away from `0`,
`n / 2`, and `n` (`c₁ n ≤ k`, `c₁ n ≤ n - k`, `c₂ n ≤ |n - 2k|`), `HGP(H', H')` achieves linear
rate `Q.logicalDim ≥ c₂² N` and square-root distance `Q.minDistance ≥ c₁ n + 1 = Ω(√N)`. -/
theorem cor_RS_asymptotic {F : Type*} [Field F] [CharP F 2] [DecidableEq F]
    {γ : F} {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (hγ : IsPrimitiveRoot γ n) {P : Matrix (Fin (n - k)) (Fin k) F}
    (hsys : (sysParityCheck P).checkedBy =
      TauCeti.reindex (TauCeti.reedSolomonCode (fun t : Fin n ↦ γ ^ (t : ℕ)) k)
        (splitEquiv n k hkn.le))
    {c₁ c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (hk_lo : c₁ * (n : ℝ) ≤ (k : ℝ))
    (hk_hi : c₁ * (n : ℝ) ≤ ((n - k : ℕ) : ℝ))
    (hsep : c₂ * (n : ℝ) ≤ |((n - k : ℕ) : ℝ) - (k : ℝ)|) :
    let H' := nonNoisyHPrime P
    let Q := hgpCSS H' H'
    c₂ ^ 2 * (2 * (n : ℝ) ^ 2) ≤ (Q.logicalDim : ℝ) ∧
      c₁ * (n : ℝ) + 1 ≤ (Q.minDistance : ℝ) := by
  obtain ⟨_, hdim_z, _, hdist, _, _⟩ := cor_RS hk1 hkn hγ hsys
  have hdim_r : 2 * (((n - k : ℕ) : ℝ) - (k : ℝ)) ^ 2 ≤
      ((hgpCSS (nonNoisyHPrime P) (nonNoisyHPrime P)).logicalDim : ℝ) := by
    have : (2 * ((n - k : ℤ) - (k : ℤ)) ^ 2 : ℝ) ≤
        ((hgpCSS (nonNoisyHPrime P) (nonNoisyHPrime P)).logicalDim : ℝ) := by
      exact_mod_cast hdim_z
    simpa [Nat.cast_sub hkn.le] using this
  have hsq : (c₂ * (n : ℝ)) ^ 2 ≤ (((n - k : ℕ) : ℝ) - (k : ℝ)) ^ 2 := by
    rw [← sq_abs (((n - k : ℕ) : ℝ) - (k : ℝ))]
    have hnn : 0 ≤ c₂ * (n : ℝ) := mul_nonneg hc₂ (Nat.cast_nonneg n)
    nlinarith
  have hdist_r : ((min (n - k + 1) (k + 1) : ℕ) : ℝ) ≤
      ((hgpCSS (nonNoisyHPrime P) (nonNoisyHPrime P)).minDistance : ℝ) :=
    Nat.cast_le.mpr hdist
  refine ⟨by nlinarith, ?_⟩
  have hmin : c₁ * (n : ℝ) + 1 ≤ ((min (n - k + 1) (k + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_min]
    exact le_min (by push_cast; linarith) (by push_cast; linarith)
  exact hmin.trans hdist_r

end CorRS

/-! ### 3. Corollary 4.5: Folded Reed–Solomon HGP instantiation -/

section CorFRS

/-- **Corollary 4.5**:
for `FRS_q^{(s)}(γ; sn; k)` over a characteristic-`2` field `F` (`1 ≤ s`, `1 ≤ k < n * s`,
`γ` primitive `(n * s)`-th root), the unfolded FRS code coincides with `RS_q(γ; sn; k)`
(`mem_frsCode_iff_frsUnfold_mem_reedSolomonCode`), admits an unpermuted systematic parity-check
matrix `[I_{sn - k} | P]` (`exists_sysParityCheck_reedSolomonCode`), and its HGP code
`Q = HGP(H', H')` with `H' = [[0, P], [Pᵀ, 0]]` has:
1. Physical length `2 (n s)²`;
2. Logical dimension `2 (n s - 2 k)² ≤ Q.logicalDim` (`≥ 2` always since `n s` is odd);
3. Quantum minimum distance `min (n s - k + 1) (k + 1) ≤ Q.minDistance`;
4. Exact noisy-syndrome `X`- and `Z`-decoding for all `(x, y, ê)` of weight
   `≤ min ((n s - k) / 2) (k / 2)`, which in particular covers every error weight up to
   `min (s * ((n - (k - 1) / s - 1) / 2)) (k / 2)`. -/
theorem cor_FRS {F : Type*} [Field F] [CharP F 2] [DecidableEq F]
    {γ : F} {s n k : ℕ} (hs : 1 ≤ s) (hk1 : 1 ≤ k) (hkn : k < n * s)
    (hγ : IsPrimitiveRoot γ (n * s)) {P : Matrix (Fin (n * s - k)) (Fin k) F}
    (hsys : (sysParityCheck P).checkedBy =
      TauCeti.reindex
        (TauCeti.reedSolomonCode (fun t : Fin (n * s) ↦ γ ^ (t : ℕ)) k)
        (splitEquiv (n * s) k hkn.le)) :
    let H' := nonNoisyHPrime P
    let Q := hgpCSS H' H'
    (∀ c : Fin n → Fin s → F,
        c ∈ InformationTheory.frsCode γ s n k ↔
          frsUnfold c ∘ splitEquiv (n * s) k hkn.le ∈ (sysParityCheck P).checkedBy) ∧
      Fintype.card (((Fin (n * s - k) ⊕ Fin k) × (Fin (n * s - k) ⊕ Fin k)) ⊕
          ((Fin (n * s - k) ⊕ Fin k) × (Fin (n * s - k) ⊕ Fin k))) = 2 * (n * s) ^ 2 ∧
      2 * ((n * s - k : ℤ) - (k : ℤ)) ^ 2 ≤ (Q.logicalDim : ℤ) ∧
      2 ≤ Q.logicalDim ∧
      min (n * s - k + 1) (k + 1) ≤ Q.minDistance ∧
      (∀ (x y ehat : (Fin (n * s - k) ⊕ Fin k) × (Fin (n * s - k) ⊕ Fin k) → F),
        hammingNorm x + hammingNorm y + hammingNorm ehat ≤
            min (s * ((n - (k - 1) / s - 1) / 2)) (k / 2) →
          rsHGPDecodeX γ hkn.le P (hgpHX H' H' *ᵥ Sum.elim x y + ehat) = (x, y, ehat)) ∧
      (∀ (x y ehat : (Fin (n * s - k) ⊕ Fin k) × (Fin (n * s - k) ⊕ Fin k) → F),
        hammingNorm x + hammingNorm y + hammingNorm ehat ≤
            min (s * ((n - (k - 1) / s - 1) / 2)) (k / 2) →
          rsHGPDecodeZ γ hkn.le P (hgpHZ H' H' *ᵥ Sum.elim x y + ehat) = (x, y, ehat)) := by
  obtain ⟨hlen, hdim_z, hdim2, hdist, hdecX, hdecZ⟩ := cor_RS hk1 hkn hγ hsys
  have hfrs_rad : s * ((n - (k - 1) / s - 1) / 2) ≤ (n * s - k) / 2 := by
    set q := (k - 1) / s
    set r := (k - 1) % s
    have hdiv : q * s + r = k - 1 := by
      rw [mul_comm]
      exact Nat.div_add_mod (k - 1) s
    have hr : r < s := Nat.mod_lt (k - 1) (by omega)
    have hk_le : k ≤ (q + 1) * s := by
      have : (q + 1) * s = q * s + s := by ring
      omega
    by_cases hnq : n ≤ q
    · have : (n - q - 1) / 2 = 0 := by omega
      simp [this]
    · have h2d : 2 * ((n - q - 1) / 2) ≤ n - q - 1 := by omega
      have hmul : s * (2 * ((n - q - 1) / 2)) ≤ s * (n - q - 1) := Nat.mul_le_mul_left s h2d
      have hright : s * (n - q - 1) = n * s - (q + 1) * s := by
        have hq1_le : q + 1 ≤ n := by omega
        have hqs_le : (q + 1) * s ≤ n * s := Nat.mul_le_mul_right s hq1_le
        have hsub : n - q - 1 = n - (q + 1) := by omega
        rw [hsub]
        zify [hq1_le, hqs_le]
        ring
      have hswap : 2 * (s * ((n - q - 1) / 2)) = s * (2 * ((n - q - 1) / 2)) := by ring
      omega
  have hmem_equiv : ∀ c : Fin n → Fin s → F,
      c ∈ InformationTheory.frsCode γ s n k ↔
        frsUnfold c ∘ splitEquiv (n * s) k hkn.le ∈ (sysParityCheck P).checkedBy := by
    intro c
    rw [mem_frsCode_iff_frsUnfold_mem_reedSolomonCode, hsys, TauCeti.mem_reindex]
    constructor
    · intro hc; exact ⟨frsUnfold c, hc, fun _ ↦ rfl⟩
    · rintro ⟨w, hw, hwe⟩
      have heq : frsUnfold c = w := funext fun t ↦ by
        simpa using (hwe ((splitEquiv (n * s) k hkn.le).symm t)).symm
      rwa [heq]
  refine ⟨hmem_equiv, hlen, hdim_z, hdim2, hdist,
    fun x y ehat hwt ↦ hdecX x y ehat (hwt.trans (min_le_min_right _ hfrs_rad)),
    fun x y ehat hwt ↦ hdecZ x y ehat (hwt.trans (min_le_min_right _ hfrs_rad))⟩

end CorFRS

/-! ### 4. Concrete characteristic-`2` non-vacuity witnesses (`GF(8)` and `GF(16)`) -/

section PolynomialWitnesses

/-- Concrete non-vacuity witness for Corollary 4.3 (`cor_RS`) over `GaloisField 2 3` (`GF(8)`):
with `n = 7, k = 3`, `HGP(H', H')` has `98` physical qubits, logical dimension `≥ 2`, quantum
minimum distance `≥ 4`, and exact noisy-syndrome decoding for all `(x, y, ê)` of total weight
`≤ 1`. -/
theorem witness_cor_RS_GF8 :
    let _ : DecidableEq (GaloisField 2 3) := Classical.decEq _
    ∃ (γ : GaloisField 2 3) (P : Matrix (Fin (7 - 3)) (Fin 3) (GaloisField 2 3)),
      IsPrimitiveRoot γ 7 ∧
      let H' := nonNoisyHPrime P
      let Q := hgpCSS H' H'
      Fintype.card (((Fin (7 - 3) ⊕ Fin 3) × (Fin (7 - 3) ⊕ Fin 3)) ⊕
          ((Fin (7 - 3) ⊕ Fin 3) × (Fin (7 - 3) ⊕ Fin 3))) = 98 ∧
        2 ≤ Q.logicalDim ∧
        4 ≤ Q.minDistance ∧
        (∀ x y ehat, hammingNorm x + hammingNorm y + hammingNorm ehat ≤ 1 →
          rsHGPDecodeX γ (by decide) P (hgpHX H' H' *ᵥ Sum.elim x y + ehat) = (x, y, ehat)) := by
  intro _
  obtain ⟨γ, hγ⟩ := exists_isPrimitiveRoot_galoisField_two 3 (by decide)
  change IsPrimitiveRoot γ 7 at hγ
  obtain ⟨P, hsys⟩ := exists_sysParityCheck_reedSolomonCode
    (injective_pow_fin_of_isPrimitiveRoot hγ) (by decide : 3 ≤ 7)
  obtain ⟨hlen, _, hdim2, hdist, hdecX, _⟩ := cor_RS (by decide) (by decide) hγ hsys
  exact ⟨γ, P, hγ, hlen, hdim2, hdist, hdecX⟩

/-- Concrete non-vacuity witness for Corollary 4.5 (`cor_FRS`) over `GaloisField 2 4` (`GF(16)`):
with `s = 3, n = 5, m = 15, k = 5`, `HGP(H', H')` has `450` physical qubits, logical dimension
`≥ 50`, quantum minimum distance `≥ 6`, and exact noisy-syndrome decoding for all `(x, y, ê)`
of total weight `≤ 2`. -/
theorem witness_cor_FRS_GF16 :
    let _ : DecidableEq (GaloisField 2 4) := Classical.decEq _
    ∃ (γ : GaloisField 2 4) (P : Matrix (Fin (5 * 3 - 5)) (Fin 5) (GaloisField 2 4)),
      IsPrimitiveRoot γ (5 * 3) ∧
      let H' := nonNoisyHPrime P
      let Q := hgpCSS H' H'
      Fintype.card (((Fin (5 * 3 - 5) ⊕ Fin 5) × (Fin (5 * 3 - 5) ⊕ Fin 5)) ⊕
          ((Fin (5 * 3 - 5) ⊕ Fin 5) × (Fin (5 * 3 - 5) ⊕ Fin 5))) = 450 ∧
        50 ≤ Q.logicalDim ∧
        6 ≤ Q.minDistance ∧
        (∀ x y ehat, hammingNorm x + hammingNorm y + hammingNorm ehat ≤ 2 →
          rsHGPDecodeX γ (by decide) P (hgpHX H' H' *ᵥ Sum.elim x y + ehat) = (x, y, ehat)) := by
  intro _
  obtain ⟨γ, hγ⟩ := exists_isPrimitiveRoot_galoisField_two 4 (by decide)
  change IsPrimitiveRoot γ (5 * 3) at hγ
  obtain ⟨P, hsys⟩ := exists_sysParityCheck_reedSolomonCode
    (injective_pow_fin_of_isPrimitiveRoot hγ) (by decide : 5 ≤ 5 * 3)
  obtain ⟨_, hlen, hdim_z, _, hdist, hdecX, _⟩ := cor_FRS (s := 3) (n := 5) (k := 5)
    (by decide) (by decide) (by decide) hγ hsys
  have h50 : 50 ≤ (hgpCSS (nonNoisyHPrime P) (nonNoisyHPrime P)).logicalDim := by
    norm_num at hdim_z
    omega
  exact ⟨γ, P, hγ, hlen, h50, hdist, fun x y ehat hwt ↦ hdecX x y ehat (by simpa using hwt)⟩

end PolynomialWitnesses

end Papers.arxiv_2510_07602

end

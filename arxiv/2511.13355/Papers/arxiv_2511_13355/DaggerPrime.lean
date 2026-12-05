module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Sobota, "A small remark on
   small-dimensional normed barrelled spaces", arXiv:2511.13355,
   https://arxiv.org/abs/2511.13355. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13355.Defs
import PaperLib.Analysis.BanachLocalTheory.Dvoretzky
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.PSeries

/-!
# Property $(\dagger')$ for Infinite-Dimensional Banach Spaces (`arXiv:2511.13355`)

This module proves Proposition `\ref{prop:daggerprim}` (`main-rev-02.tex:292-323`): every
infinite-dimensional normed space `E` over `ℝ` or `ℂ` (in particular every infinite-dimensional
Banach space) satisfies property $(\dagger')$ (`SatisfiesDaggerPrime 𝕜 E`), proved via
Dvoretzky's theorem applied to `StrongDual 𝕜 E` viewed as an infinite-dimensional real normed
space.

All declarations in this module use only standard Lean axioms.
-/

namespace Papers.arxiv_2511_13355

public section

private lemma not_finiteDimensional_real_strongDual
    {𝕜 : Type*} {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hinf : ¬ FiniteDimensional 𝕜 E) :
    ¬ FiniteDimensional ℝ (StrongDual 𝕜 E) := by
  classical
  intro hfin_real
  have hfin_k : FiniteDimensional 𝕜 (StrongDual 𝕜 E) := by
    let b := Module.finBasis ℝ (StrongDual 𝕜 E)
    have hspan : Submodule.span 𝕜 ((Finset.univ.image b : Finset (StrongDual 𝕜 E)) :
        Set (StrongDual 𝕜 E)) = ⊤ := by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
      intro f _
      have hf : f = ∑ i, (b.repr f i) • b i := (b.sum_repr f).symm
      rw [hf]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact ⟨⟨Finset.univ.image b, hspan⟩⟩
  have hfin_double : FiniteDimensional 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) :=
    ContinuousLinearMap.instModuleFinite
  exact hinf (Module.Finite.of_injective
    (NormedSpace.inclusionInDoubleDualLi 𝕜 : E →ₗᵢ[𝕜] _).toLinearMap
    (NormedSpace.inclusionInDoubleDualLi 𝕜 : E →ₗᵢ[𝕜] _).injective)

private noncomputable def quarticStart : ℕ → ℕ
  | 0 => 0
  | m + 1 => quarticStart m + (m + 1) ^ 4

private lemma quarticStart_succ (m : ℕ) :
    quarticStart (m + 1) = quarticStart m + (m + 1) ^ 4 := rfl

private lemma quarticStart_lt_succ (m : ℕ) : quarticStart m < quarticStart (m + 1) := by
  rw [quarticStart_succ]
  have hpos : 0 < (m + 1) ^ 4 := by positivity
  omega

private lemma quarticStart_strictMono : StrictMono quarticStart :=
  strictMono_nat_of_lt_succ quarticStart_lt_succ

private noncomputable def quarticBlock (m : ℕ) : Finset ℕ :=
  Finset.Icc (quarticStart m) (quarticStart (m + 1) - 1)

private lemma quarticBlock_nonempty (m : ℕ) : (quarticBlock m).Nonempty :=
  ⟨quarticStart m, Finset.mem_Icc.mpr ⟨le_rfl, by have := quarticStart_lt_succ m; omega⟩⟩

private lemma quarticBlock_card (m : ℕ) : (quarticBlock m).card = (m + 1) ^ 4 := by
  rw [quarticBlock, Nat.card_Icc, quarticStart_succ]
  have hpos : 0 < (m + 1) ^ 4 := by positivity
  omega

private lemma quarticBlock_lt {m₁ m₂ : ℕ} (hm : m₁ < m₂) {i j : ℕ}
    (hi : i ∈ quarticBlock m₁) (hj : j ∈ quarticBlock m₂) : i < j := by
  rw [quarticBlock, Finset.mem_Icc] at hi hj
  have hle : quarticStart (m₁ + 1) ≤ quarticStart m₂ :=
    quarticStart_strictMono.monotone (Nat.succ_le_of_lt hm)
  have hlt1 : quarticStart m₁ < quarticStart (m₁ + 1) := quarticStart_lt_succ m₁
  omega

private lemma exists_mem_quarticBlock (k : ℕ) : ∃ m : ℕ, k ∈ quarticBlock m := by
  classical
  have hex : ∃ m : ℕ, k < quarticStart (m + 1) :=
    ⟨k, Nat.lt_of_le_of_lt (quarticStart_strictMono.id_le k) (quarticStart_lt_succ k)⟩
  let m := Nat.find hex
  have hm_lt : k < quarticStart (m + 1) := Nat.find_spec hex
  have hm_le : quarticStart m ≤ k := by
    cases h : m with
    | zero => simp [quarticStart]
    | succ m' =>
      have hm' : m' < m := by omega
      exact not_lt.mp (Nat.find_min hex hm')
  exact ⟨m, Finset.mem_Icc.mpr ⟨hm_le, by omega⟩⟩

private lemma isIntervalPartition_quarticBlock : IsIntervalPartition quarticBlock := by
  refine isIntervalPartition_iff.mpr ⟨quarticBlock_nonempty, ?_, ?_, exists_mem_quarticBlock, ?_⟩
  · intro m
    exact ⟨quarticStart m, quarticStart (m + 1) - 1,
      by have := quarticStart_lt_succ m; omega, rfl⟩
  · intro m₁ m₂ hne
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    rcases lt_or_gt_of_ne hne with h | h
    · exact (quarticBlock_lt h hi₁ hi₂).ne rfl
    · exact (quarticBlock_lt h hi₂ hi₁).ne rfl
  · exact fun _ _ hm _ hi _ hj ↦ quarticBlock_lt hm hi hj

private noncomputable def quarticBlockIdx (k : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_mem_quarticBlock k)

private lemma mem_quarticBlock_quarticBlockIdx (k : ℕ) : k ∈ quarticBlock (quarticBlockIdx k) := by
  classical
  exact Nat.find_spec (exists_mem_quarticBlock k)

private lemma quarticBlockIdx_eq_of_mem {k m : ℕ} (hk : k ∈ quarticBlock m) :
    quarticBlockIdx k = m := by
  by_contra hne
  exact Finset.disjoint_left.mp
    ((isIntervalPartition_iff.mp isIntervalPartition_quarticBlock).2.2.1 _ _ hne)
    (mem_quarticBlock_quarticBlockIdx k) hk

private noncomputable def blockCoord (m k : ℕ) : Fin ((m + 1) ^ 4) :=
  ⟨(k - quarticStart m) % (m + 1) ^ 4, Nat.mod_lt _ (by positivity)⟩

private lemma blockCoord_val_of_mem {m k : ℕ} (hk : k ∈ quarticBlock m) :
    (blockCoord m k).1 = k - quarticStart m := by
  have hk' : k ∈ Finset.Icc (quarticStart m) (quarticStart (m + 1) - 1) := hk
  rw [Finset.mem_Icc, quarticStart_succ] at hk'
  have hpos : 0 < (m + 1) ^ 4 := by positivity
  exact Nat.mod_eq_of_lt (by omega)

private lemma blockCoord_injOn (m : ℕ) : Set.InjOn (blockCoord m) (quarticBlock m) := by
  intro k₁ hk₁ k₂ hk₂ h
  have hk₁' : k₁ ∈ Finset.Icc (quarticStart m) (quarticStart (m + 1) - 1) := hk₁
  have hk₂' : k₂ ∈ Finset.Icc (quarticStart m) (quarticStart (m + 1) - 1) := hk₂
  rw [Finset.mem_Icc] at hk₁' hk₂'
  have hval := congrArg Fin.val h
  rw [blockCoord_val_of_mem hk₁, blockCoord_val_of_mem hk₂] at hval
  omega

private lemma norm_le_abs_re_add_abs_im {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    ‖z‖ ≤ |RCLike.re z| + |RCLike.im z| := by
  have hsq : ‖z‖ ^ 2 ≤ (|RCLike.re z| + |RCLike.im z|) ^ 2 := by
    rw [RCLike.norm_sq_eq_def]
    have h1 : RCLike.re z * RCLike.re z = |RCLike.re z| ^ 2 := by rw [sq_abs, sq]
    have h2 : RCLike.im z * RCLike.im z = |RCLike.im z| ^ 2 := by rw [sq_abs, sq]
    have hnonneg : 0 ≤ 2 * |RCLike.re z| * |RCLike.im z| := by positivity
    linarith
  exact le_of_sq_le_sq hsq (by positivity)

private lemma abs_re_le_norm {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) : |RCLike.re z| ≤ ‖z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg z)
  rw [sq_abs, sq]; exact (RCLike.re_sq_le_normSq z).trans_eq (RCLike.normSq_eq_def' z)

private lemma abs_im_le_norm {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) : |RCLike.im z| ≤ ‖z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg z)
  rw [sq_abs, sq]; exact (RCLike.im_sq_le_normSq z).trans_eq (RCLike.normSq_eq_def' z)

private lemma norm_euclideanSingle_one {n : ℕ} (j : Fin n) :
    ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [PiLp.single_apply]
  have h0 : 0 ≤ ‖EuclideanSpace.single j (1 : ℝ)‖ := norm_nonneg _
  nlinarith

private lemma card_subset_quarticBlock_le
    {𝕜 : Type*} {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (m : ℕ) (S : EuclideanSpace ℝ (Fin ((m + 1) ^ 4)) →L[ℝ] StrongDual 𝕜 E)
    (hS_lower : ∀ v : EuclideanSpace ℝ (Fin ((m + 1) ^ 4)), (1 / 2 : ℝ) * ‖v‖ ≤ ‖S v‖)
    (hS_upper : ∀ v : EuclideanSpace ℝ (Fin ((m + 1) ^ 4)), ‖S v‖ ≤ ‖v‖)
    (eStar : ℕ → StrongDual 𝕜 E)
    (heStar : ∀ k ∈ quarticBlock m,
      eStar k = ‖S (EuclideanSpace.single (blockCoord m k) (1 : ℝ))‖⁻¹ •
        S (EuclideanSpace.single (blockCoord m k) (1 : ℝ)))
    {e : E} (he : ‖e‖ = 1) (ℓ : 𝕜 →+ ℝ) (hℓ : ∀ z : 𝕜, |ℓ z| ≤ ‖z‖)
    {K : Finset ℕ} (hK_sub : K ⊆ quarticBlock m)
    (hK_ge : ∀ k ∈ K, (1 : ℝ) / (2 * ((m : ℝ) + 1)) ≤ ℓ (eStar k e)) :
    (K.card : ℝ) ≤ 16 * ((m : ℝ) + 1) ^ 2 := by
  let α : Fin ((m + 1) ^ 4) → ℝ := fun j ↦ ‖S (EuclideanSpace.single j (1 : ℝ))‖⁻¹
  have hα_pos : ∀ j, 0 < α j := fun j ↦ by
    have hlow : (1 / 2 : ℝ) ≤ ‖S (EuclideanSpace.single j (1 : ℝ))‖ := by
      simpa [norm_euclideanSingle_one j] using hS_lower (EuclideanSpace.single j (1 : ℝ))
    exact inv_pos.mpr (lt_of_lt_of_le (by norm_num) hlow)
  have hα_le : ∀ j, α j ≤ 2 := fun j ↦ by
    have hlow : (1 / 2 : ℝ) ≤ ‖S (EuclideanSpace.single j (1 : ℝ))‖ := by
      simpa [norm_euclideanSingle_one j] using hS_lower (EuclideanSpace.single j (1 : ℝ))
    simpa [α] using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hlow
  let K' : Finset (Fin ((m + 1) ^ 4)) := K.image (blockCoord m)
  let v : EuclideanSpace ℝ (Fin ((m + 1) ^ 4)) :=
    ∑ k ∈ K, α (blockCoord m k) • EuclideanSpace.single (blockCoord m k) (1 : ℝ)
  have hsum_eq : ∑ k ∈ K, eStar k = S v := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [heStar k (hK_sub hk), map_smul]
  have hupper : ‖∑ k ∈ K, eStar k‖ ^ 2 ≤ 4 * (K.card : ℝ) := by
    have hv_sq : ‖v‖ ^ 2 ≤ 4 * (K.card : ℝ) := by
      have hv_eq : v = ∑ j ∈ K', α j • EuclideanSpace.single j (1 : ℝ) := by
        symm
        exact Finset.sum_image fun k₁ hk₁ k₂ hk₂ h ↦
          blockCoord_injOn m (hK_sub hk₁) (hK_sub hk₂) h
      rw [EuclideanSpace.real_norm_sq_eq, hv_eq]
      have hcoord : ∀ i : Fin ((m + 1) ^ 4),
          (∑ j ∈ K', α j • EuclideanSpace.single j (1 : ℝ)) i =
            if i ∈ K' then α i else 0 := by
        intro i
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp_rw [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
        split_ifs with hi
        · rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [hji.symm]
          · intro hi'; exact (hi' hi).elim
        · exact Finset.sum_eq_zero fun j hj ↦ by simp [show i ≠ j from fun h ↦ hi (h ▸ hj)]
      calc
        ∑ i : Fin ((m + 1) ^ 4), ((∑ j ∈ K', α j • EuclideanSpace.single j (1 : ℝ)) i) ^ 2
            = ∑ i : Fin ((m + 1) ^ 4), (if i ∈ K' then α i else 0) ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i]
        _ = ∑ i ∈ K', (α i) ^ 2 := by
              have hsq_ite : ∀ i : Fin ((m + 1) ^ 4),
                  (if i ∈ K' then α i else 0) ^ 2 = if i ∈ K' then (α i) ^ 2 else 0 :=
                fun i ↦ by split_ifs <;> simp
              simp_rw [hsq_ite]
              rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ ≤ ∑ _i ∈ K', (4 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              have h0 := (hα_pos i).le; have h2 := hα_le i; nlinarith
        _ = 4 * (K'.card : ℝ) := by simp [mul_comm]
        _ ≤ 4 * (K.card : ℝ) := by gcongr; exact Finset.card_image_le
    calc
      ‖∑ k ∈ K, eStar k‖ ^ 2 = ‖S v‖ ^ 2 := by rw [hsum_eq]
      _ ≤ ‖v‖ ^ 2 := by
          have h1 := hS_upper v; have h0 := norm_nonneg (S v); nlinarith
      _ ≤ 4 * (K.card : ℝ) := hv_sq
  have hlower : (K.card : ℝ) * ((1 : ℝ) / (2 * ((m : ℝ) + 1))) ≤ ‖∑ k ∈ K, eStar k‖ := by
    calc
      (K.card : ℝ) * ((1 : ℝ) / (2 * ((m : ℝ) + 1)))
          = ∑ _k ∈ K, ((1 : ℝ) / (2 * ((m : ℝ) + 1))) := by simp
      _ ≤ ∑ k ∈ K, ℓ (eStar k e) := Finset.sum_le_sum hK_ge
      _ = ℓ ((∑ k ∈ K, eStar k) e) := by rw [FunLike.coe_sum, Finset.sum_apply, map_sum]
      _ ≤ |ℓ ((∑ k ∈ K, eStar k) e)| := le_abs_self _
      _ ≤ ‖(∑ k ∈ K, eStar k) e‖ := hℓ _
      _ ≤ ‖∑ k ∈ K, eStar k‖ * ‖e‖ := (∑ k ∈ K, eStar k).le_opNorm e
      _ = ‖∑ k ∈ K, eStar k‖ := by rw [he, mul_one]
  rcases Nat.eq_zero_or_pos K.card with h0 | hpos
  · rw [h0, Nat.cast_zero]; positivity
  · have hK_pos : (0 : ℝ) < (K.card : ℝ) := Nat.cast_pos.mpr hpos
    have hsq : ((K.card : ℝ) * ((1 : ℝ) / (2 * ((m : ℝ) + 1)))) ^ 2 ≤ 4 * (K.card : ℝ) := by
      have h0 : 0 ≤ (K.card : ℝ) * ((1 : ℝ) / (2 * ((m : ℝ) + 1))) := by positivity
      calc
        ((K.card : ℝ) * ((1 : ℝ) / (2 * ((m : ℝ) + 1)))) ^ 2
            ≤ ‖∑ k ∈ K, eStar k‖ ^ 2 := by nlinarith
        _ ≤ 4 * (K.card : ℝ) := hupper
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hdiv : (K.card : ℝ) * (((1 : ℝ) / (2 * ((m : ℝ) + 1))) ^ 2) ≤ 4 := by nlinarith
    have hdiv2 : (K.card : ℝ) ≤ 4 / ((1 : ℝ) / (2 * ((m : ℝ) + 1))) ^ 2 :=
      (le_div_iff₀ (by positivity)).mpr hdiv
    have hrhs : 4 / ((1 : ℝ) / (2 * ((m : ℝ) + 1))) ^ 2 = 16 * ((m : ℝ) + 1) ^ 2 := by
      field_simp [hm_pos.ne']; ring
    linarith

/-- **Proposition `prop:daggerprim`** (`main-rev-02.tex:292-323`): every infinite-dimensional
normed space (in particular every infinite-dimensional Banach space) over `ℝ` or `ℂ` satisfies
property $(\dagger')$. -/
theorem prop_daggerprim {𝕜 : Type*} {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E) :
    SatisfiesDaggerPrime 𝕜 E := by
  have hreal_inf : ¬ FiniteDimensional ℝ (StrongDual 𝕜 E) :=
    not_finiteDimensional_real_strongDual hinf
  have hdv : ∀ m : ℕ, ∃ S : EuclideanSpace ℝ (Fin ((m + 1) ^ 4)) →L[ℝ] StrongDual 𝕜 E,
      (∀ v, (1 / 2 : ℝ) * ‖v‖ ≤ ‖S v‖) ∧ (∀ v, ‖S v‖ ≤ ‖v‖) := by
    intro m
    obtain ⟨T, hT⟩ := TauCeti.exists_almost_euclidean_embedding_of_not_finiteDimensional
      (X := StrongDual 𝕜 E) hreal_inf ((m + 1) ^ 4) (ε := (1 / 3 : ℝ)) (by norm_num)
    refine ⟨(3 / 4 : ℝ) • T, fun v ↦ ?_, fun v ↦ ?_⟩
    · have h1 := (hT v).1
      rw [smul_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
    · have h2 := (hT v).2
      rw [smul_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
  choose S hS_lower hS_upper using hdv
  let fStar : ∀ m : ℕ, Fin ((m + 1) ^ 4) → StrongDual 𝕜 E := fun m j ↦
    ‖S m (EuclideanSpace.single j (1 : ℝ))‖⁻¹ • S m (EuclideanSpace.single j (1 : ℝ))
  let eStar : ℕ → StrongDual 𝕜 E := fun k ↦
    fStar (quarticBlockIdx k) (blockCoord (quarticBlockIdx k) k)
  rw [satisfiesDaggerPrime_iff]
  refine ⟨eStar, quarticBlock, ?_, isIntervalPartition_quarticBlock, ?_⟩
  · intro k
    let m := quarticBlockIdx k
    let j := blockCoord m k
    have hlow : (1 / 2 : ℝ) ≤ ‖S m (EuclideanSpace.single j (1 : ℝ))‖ := by
      simpa [norm_euclideanSingle_one j] using hS_lower m (EuclideanSpace.single j (1 : ℝ))
    have hpos : 0 < ‖S m (EuclideanSpace.single j (1 : ℝ))‖ :=
      lt_of_lt_of_le (by norm_num) hlow
    change ‖‖S m (EuclideanSpace.single j (1 : ℝ))‖⁻¹ •
      S m (EuclideanSpace.single j (1 : ℝ))‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  · intro e he
    have heStar_block : ∀ m k, k ∈ quarticBlock m →
        eStar k = ‖S m (EuclideanSpace.single (blockCoord m k) (1 : ℝ))‖⁻¹ •
          S m (EuclideanSpace.single (blockCoord m k) (1 : ℝ)) := by
      intro m k hk
      dsimp [eStar, fStar]
      rw [quarticBlockIdx_eq_of_mem hk]
    have hle : ∀ m : ℕ,
        (((quarticBlock m).filter fun i ↦ (1 : ℝ) / ((m : ℝ) + 1) ≤ ‖eStar i e‖).card : ℝ) /
          ((quarticBlock m).card : ℝ) ≤ 64 / ((m : ℝ) + 1) ^ 2 := by
      intro m
      let c : ℝ := (1 : ℝ) / (2 * ((m : ℝ) + 1))
      let J := (quarticBlock m).filter fun i ↦ (1 : ℝ) / ((m : ℝ) + 1) ≤ ‖eStar i e‖
      let J₁ := (quarticBlock m).filter fun i ↦ c ≤ RCLike.re (eStar i e)
      let J₂ := (quarticBlock m).filter fun i ↦ c ≤ (-RCLike.re) (eStar i e)
      let J₃ := (quarticBlock m).filter fun i ↦ c ≤ RCLike.im (eStar i e)
      let J₄ := (quarticBlock m).filter fun i ↦ c ≤ (-RCLike.im) (eStar i e)
      have hJ_sub : J ⊆ J₁ ∪ J₂ ∪ J₃ ∪ J₄ := by
        intro k hk
        rw [Finset.mem_filter] at hk
        have hkI : k ∈ quarticBlock m := hk.1
        have htri := hk.2.trans (norm_le_abs_re_add_abs_im (eStar k e))
        have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have h2c : (1 : ℝ) / ((m : ℝ) + 1) = c + c := by
          dsimp [c]; field_simp [hm_pos.ne']; ring
        rw [h2c] at htri
        by_cases hre : c ≤ |RCLike.re (eStar k e)|
        · rcases le_abs.mp hre with hpos | hneg
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkI, hpos⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hkI, hneg⟩)))
        · rcases le_abs.mp (show c ≤ |RCLike.im (eStar k e)| by linarith) with hpos | hneg
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hkI, hpos⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hkI, hneg⟩)
      have hc1 : (J₁.card : ℝ) ≤ 16 * ((m : ℝ) + 1) ^ 2 :=
        card_subset_quarticBlock_le m (S m) (hS_lower m) (hS_upper m) eStar (heStar_block m) he
          RCLike.re abs_re_le_norm (Finset.filter_subset _ _)
          (fun k hk ↦ (Finset.mem_filter.mp hk).2)
      have hc2 : (J₂.card : ℝ) ≤ 16 * ((m : ℝ) + 1) ^ 2 :=
        card_subset_quarticBlock_le m (S m) (hS_lower m) (hS_upper m) eStar (heStar_block m) he
          (-RCLike.re) (fun z ↦ by simpa using abs_re_le_norm z)
          (Finset.filter_subset _ _) (fun k hk ↦ (Finset.mem_filter.mp hk).2)
      have hc3 : (J₃.card : ℝ) ≤ 16 * ((m : ℝ) + 1) ^ 2 :=
        card_subset_quarticBlock_le m (S m) (hS_lower m) (hS_upper m) eStar (heStar_block m) he
          RCLike.im abs_im_le_norm (Finset.filter_subset _ _)
          (fun k hk ↦ (Finset.mem_filter.mp hk).2)
      have hc4 : (J₄.card : ℝ) ≤ 16 * ((m : ℝ) + 1) ^ 2 :=
        card_subset_quarticBlock_le m (S m) (hS_lower m) (hS_upper m) eStar (heStar_block m) he
          (-RCLike.im) (fun z ↦ by simpa using abs_im_le_norm z)
          (Finset.filter_subset _ _) (fun k hk ↦ (Finset.mem_filter.mp hk).2)
      have hJ_card : (J.card : ℝ) ≤ 64 * ((m : ℝ) + 1) ^ 2 := by
        have hle1 : J.card ≤ J₁.card + J₂.card + J₃.card + J₄.card := by
          calc
            J.card ≤ (J₁ ∪ J₂ ∪ J₃ ∪ J₄).card := Finset.card_le_card hJ_sub
            _ ≤ (J₁ ∪ J₂ ∪ J₃).card + J₄.card := Finset.card_union_le _ _
            _ ≤ (J₁ ∪ J₂).card + J₃.card + J₄.card :=
                Nat.add_le_add_right (Finset.card_union_le _ _) _
            _ ≤ J₁.card + J₂.card + J₃.card + J₄.card :=
                Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
        have hle1R : (J.card : ℝ) ≤
            (J₁.card : ℝ) + (J₂.card : ℝ) + (J₃.card : ℝ) + (J₄.card : ℝ) := by exact_mod_cast hle1
        linarith
      have hI_card : ((quarticBlock m).card : ℝ) = ((m : ℝ) + 1) ^ 4 := by
        rw [quarticBlock_card]; push_cast; rfl
      rw [hI_card]
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      calc
        (J.card : ℝ) / ((m : ℝ) + 1) ^ 4
            ≤ (64 * ((m : ℝ) + 1) ^ 2) / ((m : ℝ) + 1) ^ 4 := by gcongr
        _ = 64 / ((m : ℝ) + 1) ^ 2 := by field_simp [hm_pos.ne']
    have hsum_dom : Summable fun m : ℕ ↦ (64 : ℝ) / ((m : ℝ) + 1) ^ 2 := by
      have h1 : Summable fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹ := Real.summable_nat_pow_inv.mpr (by norm_num)
      have h2 : Summable fun m : ℕ ↦ ((((m + 1 : ℕ) : ℝ)) ^ 2)⁻¹ := (summable_nat_add_iff 1).mpr h1
      simpa [div_eq_mul_inv] using h2.mul_left (64 : ℝ)
    exact Summable.of_nonneg_of_le (fun m ↦ by positivity) hle hsum_dom

end

end Papers.arxiv_2511_13355

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shankhadeep Mondal, Deguang Han, R. N.
   Mohapatra, "Optimal K dual frames and pairs in the presence of erasures", arXiv:2508.01964
   (v1), https://arxiv.org/abs/2508.01964. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_01964.DualPairs
public import Papers.arxiv_2508_01964.FixedFrameSpectralLinear
public import Papers.arxiv_2508_01964.FixedFrameSpectralTwo

/-!
# Joint-Hypothesis and Branch Witnesses for Fixed-Frame Spectral Optimality

Joint-hypothesis non-vacuity and branch witnesses on `EuclideanSpace ℝ (Fin 2)` for Section 4.2
of Mondal, Han, and Mohapatra (`arXiv:2508.01964v1`), verified solely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Linearly connected and redundancy-distribution witnesses: `spectralLinearlyConnected_witness`,
  `spectralRedundancyDist_witness`.
* Canonical `K`-dual optimality and non-optimality witnesses: `spectralUncountable_witness`,
  `spectralNotOptimalDep_witness`.
* Two-erasure spectral-error and `2`-uniform branch witnesses:
  `singleMaxPosOffDiag_isDual_witness`, `negTracePosOffDiagTwoUniform_witness`.

## Source correspondence

`arxiv_new_Optimal_dual_k-frame_for_erasures___2_.tex`
(`arXiv:2508.01964v1`), Section 4.2: Theorem 4.10 (`theorem4point3`), Lemma 4.12 (`lemma4point10`),
Theorem 4.13 (ll. 869–871), Theorems 4.14–4.15 (`prop3point4`, `thm3point4`), Proposition 4.17
(ll. 933–935), Proposition 4.18 (`thm3point2`), and the `tr(K) < 0`, `c > 0` branch of
`minDualSpectralError_two_eq_of_isTwoUniformDual` (Theorem 4.20 proof, l. 1100).

## Formalization notes

See `Papers/arxiv_2508_01964/README.md` (`## Formalization Notes`).
-/

public section
noncomputable section

namespace Papers.arxiv_2508_01964

open Module (finrank)
open scoped InnerProductSpace InnerProduct ComplexConjugate

/-! ### Joint-Hypothesis Non-Vacuity Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section JointWitnesses

private lemma diagFinTwo_nonneg {d₀ d₁ : ℝ} (h₀ : 0 ≤ d₀) (h₁ : 0 ≤ d₁) :
    0 ≤ ContinuousLinearMap.diagFinTwo d₀ d₁ := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.diagFinTwo_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · simp only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real,
      ContinuousLinearMap.diagFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma norm_sq_eucFinTwo (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_adjoint_diagFinTwo (d₀ d₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖(ContinuousLinearMap.diagFinTwo d₀ d₁).adjoint x‖ ^ 2 =
      d₀ ^ 2 * x 0 ^ 2 + d₁ ^ 2 * x 1 ^ 2 := by
  have hsym : (ContinuousLinearMap.diagFinTwo d₀ d₁).toLinearMap.IsSymmetric := fun u v ↦ by
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.diagFinTwo_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [(ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hsym).adjoint_eq,
    norm_sq_eucFinTwo, ContinuousLinearMap.diagFinTwo_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma inner_canonicalKDual_diagFinTwo {ι : Type*} {d₀ d₁ a b : ℝ} (hd₀ : d₀ ≠ 0)
    (hd₁ : d₁ ≠ 0) (F : ι → EuclideanSpace ℝ (Fin 2)) (i : ι)
    (hF : F i = WithLp.toLp 2 ![a, b]) :
    ⟪canonicalKDual ℝ (ContinuousLinearMap.diagFinTwo d₀ d₁) F i, F i⟫_ℝ =
      d₀⁻¹ * a ^ 2 + d₁⁻¹ * b ^ 2 := by
  let K := ContinuousLinearMap.diagFinTwo d₀ d₁
  let Kinv := ContinuousLinearMap.diagFinTwo d₀⁻¹ d₁⁻¹
  let hcl := Submodule.isClosed_of_finiteDimensional K.range
  have hmp : K.moorePenrose hcl = Kinv := by
    symm; refine (K.eq_moorePenrose_iff_isMoorePenroseInverse hcl Kinv).mp ?_
    have h1 : K.toLinearMap ∘ₗ Kinv.toLinearMap = LinearMap.id := by
      ext x j; fin_cases j <;> simp [K, Kinv, hd₀, hd₁]
    have h2 : Kinv.toLinearMap ∘ₗ K.toLinearMap = LinearMap.id := by
      ext x j; fin_cases j <;> simp [K, Kinv, hd₀, hd₁]
    exact ⟨by rw [← LinearMap.comp_assoc, h1, LinearMap.id_comp],
      by rw [← LinearMap.comp_assoc, h2, LinearMap.id_comp],
      by rw [h1]; exact fun _ _ ↦ rfl, by rw [h2]; exact fun _ _ ↦ rfl⟩
  rw [canonicalKDual_apply, hmp, hF]
  simp only [Kinv, ContinuousLinearMap.diagFinTwo_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma inner_toLp_finTwo_left (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)), x⟫_ℝ = a * x 0 + b * x 1 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma linearIndependent_of_eq_singleton {𝕜 E ι : Type*} [DivisionRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {F : ι → E} {s : Finset ι} {i₀ : ι}
    (hs : s = {i₀}) (hF : F i₀ ≠ 0) :
    LinearIndependent 𝕜 (fun i : ↥s ↦ F i.1) := by
  subst hs; rw [Fintype.linearIndependent_iff]; intro g hg r
  let r₀ : ↥({i₀} : Finset ι) := ⟨i₀, Finset.mem_singleton_self i₀⟩
  have hsum : (∑ i : ↥({i₀} : Finset ι), g i • F i.1) = g r₀ • F i₀ :=
    Finset.sum_eq_single r₀ (fun b _ hb ↦ absurd (Subtype.ext (Finset.mem_singleton.mp b.2)) hb)
      (fun h ↦ absurd (Finset.mem_univ r₀) h)
  rw [hsum, smul_eq_zero] at hg
  exact (Subtype.ext (Finset.mem_singleton.mp r.2) : r = r₀) ▸ hg.resolve_right hF

private lemma linearIndependent_pair_eucFinTwo {F : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    {a b : Fin 3} (hab : a ≠ b) (hdet : F a 0 * F b 1 - F a 1 * F b 0 ≠ 0) :
    LinearIndependent ℝ (fun r : ↥(insert a {b} : Finset (Fin 3)) ↦ F r.1) := by
  rw [Fintype.linearIndependent_iff]; intro g hg r
  let ra : ↥(insert a {b} : Finset (Fin 3)) := ⟨a, Finset.mem_insert_self a {b}⟩
  let rb : ↥(insert a {b} : Finset (Fin 3)) :=
    ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
  have huniv : (Finset.univ : Finset ↥(insert a {b} : Finset (Fin 3))) = {ra, rb} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      true_iff, ra, rb]; exact (Finset.mem_insert.mp x.2).imp id Finset.mem_singleton.mp
  rw [huniv, Finset.sum_pair (fun h ↦ hab (congrArg Subtype.val h))] at hg
  have h0 : g ra * F a 0 + g rb * F b 0 = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
  have h1 : g ra * F a 1 + g rb * F b 1 = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
  rcases Finset.mem_insert.mp r.2 with h | h
  · exact (Subtype.ext h : r = ra) ▸ (mul_eq_zero.mp (by
      linear_combination F b 1 * h0 - F b 0 * h1 :
      g ra * (F a 0 * F b 1 - F a 1 * F b 0) = 0)).resolve_right hdet
  · exact (Subtype.ext (Finset.mem_singleton.mp h) : r = rb) ▸ (mul_eq_zero.mp (by
      linear_combination -F a 1 * h0 + F a 0 * h1 :
      g rb * (F a 0 * F b 1 - F a 1 * F b 0) = 0)).resolve_right hdet

private lemma canonicalSpectralMax_singleton_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Zero ι] (K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (F : ι → EuclideanSpace ℝ (Fin 2)) {M : ℝ} (hM : 0 < M)
    (h0 : ⟪canonicalKDual ℝ K F 0, F 0⟫_ℝ = M)
    (hlt : ∀ i : ι, i ≠ 0 →
      0 ≤ ⟪canonicalKDual ℝ K F i, F i⟫_ℝ ∧ ⟪canonicalKDual ℝ K F i, F i⟫_ℝ < M) :
    canonicalSpectralMax ℝ K F = M ∧
      canonicalSpectralMaxIndices ℝ K F = {0} ∧
      canonicalSpectralSubIndices ℝ K F = Finset.univ.erase 0 := by
  have hnorm0 : ‖⟪canonicalKDual ℝ K F 0, F 0⟫_ℝ‖ = M := by rw [h0, Real.norm_of_nonneg hM.le]
  have hnorm_lt : ∀ i : ι, i ≠ 0 → ‖⟪canonicalKDual ℝ K F i, F i⟫_ℝ‖ < M := fun i hi ↦ by
    rw [Real.norm_of_nonneg (hlt i hi).1]; exact (hlt i hi).2
  have hMax : canonicalSpectralMax ℝ K F = M := by
    rw [canonicalSpectralMax_def, spectralError_one_eq_sup']
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
      (hnorm0 ▸ Finset.le_sup' (fun j : ι ↦ ‖⟪canonicalKDual ℝ K F j, F j⟫_ℝ‖)
        (Finset.mem_univ 0))
    rcases eq_or_ne i 0 with rfl | hi
    · exact hnorm0.le
    · exact (hnorm_lt i hi).le
  refine ⟨hMax, ?_, ?_⟩
  · ext i; rw [mem_canonicalSpectralMaxIndices_iff, hMax, Finset.mem_singleton]
    rcases eq_or_ne i 0 with rfl | hi
    · exact ⟨fun _ ↦ rfl, fun _ ↦ hnorm0⟩
    · exact ⟨fun h ↦ absurd h (hnorm_lt i hi).ne, fun h ↦ absurd h hi⟩
  · ext i; rw [mem_canonicalSpectralSubIndices_iff, hMax, Finset.mem_erase,
      and_iff_left (Finset.mem_univ i)]
    rcases eq_or_ne i 0 with rfl | hi
    · exact ⟨fun h ↦ absurd (hnorm0 ▸ h) (lt_irrefl M), fun h ↦ absurd rfl h⟩
    · exact ⟨fun _ ↦ hi, fun _ ↦ hnorm_lt i hi⟩

private lemma isLinearlyConnected_mercedesBenzFinThree :
    FiniteFrame.IsLinearlyConnected ℝ mercedesBenzFinThree := by
  have hs23_pos : 0 < Real.sqrt (2 / 3) := Real.sqrt_pos.mpr (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hne : ∀ i : Fin 3, mercedesBenzFinThree i ≠ 0 := fun i hi ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hi
    fin_cases i <;> simp only [mercedesBenzFinThree_def, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, PiLp.zero_apply] at h0 <;> linarith
  have hpair : ∀ (a b c : Fin 3), a ≠ b → a ≠ c → b ≠ c →
      (∀ k : Fin 2, mercedesBenzFinThree a k + mercedesBenzFinThree b k +
        mercedesBenzFinThree c k = 0) →
      mercedesBenzFinThree b 0 * mercedesBenzFinThree c 1 -
        mercedesBenzFinThree b 1 * mercedesBenzFinThree c 0 ≠ 0 →
      FiniteFrame.IsLinearlyConnectedPair ℝ mercedesBenzFinThree a b :=
    fun a b c hab hac hbc hsum hdet ↦
      ⟨{c}, -1, fun _ ↦ -1, Finset.notMem_singleton.mpr hac, Finset.notMem_singleton.mpr hbc,
        by norm_num, by simp, linearIndependent_pair_eucFinTwo hbc hdet, by
          rw [Finset.sum_singleton]; ext k
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          linarith [hsum k]⟩
  have hsum : ∀ k : Fin 2, mercedesBenzFinThree 0 k + mercedesBenzFinThree 1 k +
      mercedesBenzFinThree 2 k = 0 := fun k ↦ by
    revert k; rw [Fin.forall_fin_two]
    simp only [mercedesBenzFinThree_def, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> ring
  have hdet12 : mercedesBenzFinThree 1 0 * mercedesBenzFinThree 2 1 -
      mercedesBenzFinThree 1 1 * mercedesBenzFinThree 2 0 ≠ 0 := by
    rw [show mercedesBenzFinThree 1 0 * mercedesBenzFinThree 2 1 -
        mercedesBenzFinThree 1 1 * mercedesBenzFinThree 2 0 =
        Real.sqrt (2 / 3) * Real.sqrt (2 / 3) * (Real.sqrt 3 / 2) by
      simp only [mercedesBenzFinThree_def, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring]
    positivity
  have hdet20 : mercedesBenzFinThree 2 0 * mercedesBenzFinThree 0 1 -
      mercedesBenzFinThree 2 1 * mercedesBenzFinThree 0 0 ≠ 0 := by
    rw [show mercedesBenzFinThree 2 0 * mercedesBenzFinThree 0 1 -
        mercedesBenzFinThree 2 1 * mercedesBenzFinThree 0 0 =
        Real.sqrt (2 / 3) * Real.sqrt (2 / 3) * (Real.sqrt 3 / 2) by
      simp only [mercedesBenzFinThree_def, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring]
    positivity
  have h01 := hpair 0 1 2 (by decide) (by decide) (by decide) hsum hdet12
  have h12 := hpair 1 2 0 (by decide) (by decide) (by decide)
    (fun k ↦ by linarith [hsum k]) hdet20
  have h02 := h01.trans h12
  intro i j; fin_cases i <;> fin_cases j <;> first
    | exact FiniteFrame.isLinearlyConnectedPair_self_iff.mpr (hne _)
    | exact h01 | exact h02 | exact h12 | exact h01.symm | exact h02.symm | exact h12.symm

private def splitDecompPart : Fin 2 → Finset (Fin 3)
  | 0 => {0, 1}
  | 1 => {2}

private lemma splitFrameFinThree_zero :
    FiniteFrame.splitFrameFinThree 0 = WithLp.toLp 2 ![1, 0] := rfl

private lemma splitFrameFinThree_one :
    FiniteFrame.splitFrameFinThree 1 = WithLp.toLp 2 ![1, 0] := rfl

private lemma splitFrameFinThree_two :
    FiniteFrame.splitFrameFinThree 2 = WithLp.toLp 2 ![0, 1] := rfl

private lemma splitDecomp_isLinearlyConnected_part : ∀ j : Fin 2,
    FiniteFrame.IsLinearlyConnected ℝ
      (fun i : ↥(splitDecompPart j) ↦ FiniteFrame.splitFrameFinThree i.1) := by
  have h01 : ∀ i ∈ splitDecompPart 0,
      FiniteFrame.splitFrameFinThree i = WithLp.toLp 2 ![1, 0] := fun i hi ↦ by
    rcases Finset.mem_insert.mp hi with rfl | h
    · exact splitFrameFinThree_zero
    · rw [Finset.mem_singleton.mp h]; exact splitFrameFinThree_one
  rw [Fin.forall_fin_two]; refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
  · have ha0 := h01 a.1 a.2; have hb0 := h01 b.1 b.2
    have hne_b : FiniteFrame.splitFrameFinThree b.1 ≠ 0 := fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hb0.symm.trans h)
      norm_num at h0
    refine ⟨∅, 1, 0, Finset.notMem_empty a, Finset.notMem_empty b, one_ne_zero, by simp, ?_, ?_⟩
    · let u : Unique ↥(insert b (∅ : Finset ↥(splitDecompPart 0))) :=
        { default := ⟨b, Finset.mem_insert_self b ∅⟩
          uniq := fun r ↦ Subtype.ext (Finset.mem_singleton.mp r.2) }
      exact (@linearIndependent_unique_iff _ _ _ _ _ _ _ _ _ u).mpr hne_b
    · dsimp; rw [add_zero, one_smul, ha0, hb0]
  · have ha2 : a.1 = 2 := Finset.mem_singleton.mp a.2
    have hb2 : b.1 = 2 := Finset.mem_singleton.mp b.2
    have hab : a = b := Subtype.ext (ha2.trans hb2.symm)
    subst hab
    refine FiniteFrame.isLinearlyConnectedPair_self_iff.mpr fun h ↦ ?_
    rw [ha2, splitFrameFinThree_two] at h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; norm_num at h1

private lemma splitDecomp_isInternal :
    DirectSum.IsInternal (fun j : Fin 2 ↦
      Submodule.span ℝ (FiniteFrame.splitFrameFinThree '' (splitDecompPart j : Set (Fin 3)))) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  let Q : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := fun j ↦
    Submodule.span ℝ (FiniteFrame.splitFrameFinThree '' (splitDecompPart j : Set (Fin 3)))
  change iSupIndep Q ∧ ⨆ j : Fin 2, Q j = ⊤
  have hQ0 : Q 0 = Submodule.span ℝ {WithLp.toLp 2 ![1, 0]} :=
    le_antisymm (Submodule.span_le.mpr <| by
      rintro _ ⟨i, hi, rfl⟩; fin_cases i <;>
        [exact Submodule.subset_span rfl; exact Submodule.subset_span rfl;
          simp [splitDecompPart] at hi])
      (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr <|
        Submodule.subset_span ⟨0, by decide, splitFrameFinThree_zero⟩)
  have hQ1 : Q 1 = Submodule.span ℝ {WithLp.toLp 2 ![0, 1]} :=
    le_antisymm (Submodule.span_le.mpr <| by
      rintro _ ⟨i, hi, rfl⟩; fin_cases i <;>
        [simp [splitDecompPart] at hi; simp [splitDecompPart] at hi;
          exact Submodule.subset_span rfl])
      (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr <|
        Submodule.subset_span ⟨2, by decide, splitFrameFinThree_two⟩)
  have hdisj01 : Disjoint (Q 0) (Q 1) := by
    rw [disjoint_iff, Submodule.eq_bot_iff]; rintro x ⟨hx0, hx1⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hQ0 ▸ hx0)
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hQ1 ▸ hx1)
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hb
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_zero, mul_one] at h0
    rw [← h0, zero_smul]
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_def]; intro j; fin_cases j <;> dsimp
    · rw [show (⨆ k ≠ (0 : Fin 2), Q k) = Q 1 from le_antisymm
        (iSup₂_le fun k hk ↦ by fin_cases k <;> [exact absurd rfl hk; exact le_rfl])
        (le_iSup₂_of_le 1 (by decide) le_rfl)]; exact hdisj01
    · rw [show (⨆ k ≠ (1 : Fin 2), Q k) = Q 0 from le_antisymm
        (iSup₂_le fun k hk ↦ by fin_cases k <;> [exact le_rfl; exact absurd rfl hk])
        (le_iSup₂_of_le 0 (by decide) le_rfl)]; exact hdisj01.symm
  · rw [eq_top_iff]; intro x _
    have hx : x = x 0 • WithLp.toLp 2 ![1, 0] + x 1 • WithLp.toLp 2 ![0, 1] := by
      ext k; fin_cases k <;> simp
    rw [hx]; exact Submodule.add_mem _
      (Submodule.mem_iSup_of_mem (0 : Fin 2)
        (hQ0 ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      (Submodule.mem_iSup_of_mem (1 : Fin 2)
        (hQ1 ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)))

private def splitDecompFinThree :
    FiniteFrame.LinearlyConnectedDecomp ℝ (Fin 2) FiniteFrame.splitFrameFinThree where
  part := splitDecompPart
  part_nonempty j := by fin_cases j <;> decide
  pairwiseDisjoint j₁ _ j₂ _ hne := by
    fin_cases j₁ <;> fin_cases j₂ <;> first | exact absurd rfl hne | decide
  biUnion_part := by decide
  isLinearlyConnected_part := splitDecomp_isLinearlyConnected_part
  isInternal := splitDecomp_isInternal

@[simp]
private lemma splitDecompFinThree_part_zero : splitDecompFinThree.part 0 = {0, 1} := rfl

@[simp]
private lemma splitDecompFinThree_part_one : splitDecompFinThree.part 1 = {2} := rfl

/-- Joint non-vacuity witness for linearly connected Parseval `K`-frame `1`-erasure spectral
optimality on `EuclideanSpace ℝ (Fin 2)` with `ι = Fin 3` (`N = 3 > n = 2`), `K = 1`, and
`F = mercedesBenzFinThree`. -/
theorem spectralLinearlyConnected_witness :
    let K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := 1
    let F : Fin 3 → EuclideanSpace ℝ (Fin 2) := mercedesBenzFinThree
    0 ≤ K ∧ KFrame.IsParseval ℝ K F ∧ FiniteFrame.IsLinearlyConnected ℝ F ∧
      minDualSpectralError ℝ K F 1 = 2 / 3 ∧
      ∃ G : Fin 3 → EuclideanSpace ℝ (Fin 2),
        SpectrallyOptimalDual ℝ K F 1 G ∧ IsOneUniformDual ℝ K F G := by
  intro K F
  have hK : 0 ≤ K :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
  have h2u : IsTwoUniformDualPair ℝ K F F := isTwoUniformDualPair_mercedesBenzFinThree
  have hpair : KFrame.IsDualPair ℝ K F F :=
    (isOneUniformDualPair_iff.mp (isTwoUniformDualPair_iff.mp h2u).1).1
  have hParseval : KFrame.IsParseval ℝ K F := by
    rw [KFrame.isParseval_iff_frameOp_eq]; refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [FiniteFrame.frameOp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.isPositive_one.isSelfAdjoint.adjoint_eq]
    exact hpair.1 x
  have hconn : FiniteFrame.IsLinearlyConnected ℝ F := isLinearlyConnected_mercedesBenzFinThree
  obtain ⟨hmin, G, hopt, hunif⟩ :=
    exists_spectrallyOptimalDual_one_of_isParseval_isLinearlyConnected hK hParseval hconn
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) K.toLinearMap = 2 := by
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) LinearMap.id = 2
    rw [LinearMap.trace_id, finrank_euclideanSpace_fin]; norm_num
  rw [htr, RCLike.re_to_real, Fintype.card_fin] at hmin
  norm_num at hmin
  exact ⟨hK, hParseval, hconn, hmin, G, hopt, hunif⟩

/-- Joint non-vacuity witness for `exists_isDual_inner_eq_redundancyDist` and
`minDualSpectralError_one_eq_sup_redundancyDist` on `EuclideanSpace ℝ (Fin 2)` with `ι = Fin 3`,
`κ = Fin 2`, `K = diag(4, 1)`, and `F = FiniteFrame.splitFrameFinThree`, yielding distinct part
redundancies `2` and `1` and `minDualSpectralError ℝ K F 1 = 2`. -/
theorem spectralRedundancyDist_witness :
    let K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.diagFinTwo 4 1
    let F : Fin 3 → EuclideanSpace ℝ (Fin 2) := FiniteFrame.splitFrameFinThree
    0 ≤ K ∧ KFrame.IsFrame ℝ K F ∧
      ∃ (D : FiniteFrame.LinearlyConnectedDecomp ℝ (Fin 2) F)
        (hinv : ∀ j : Fin 2, ∀ x ∈ D.subspace j, K x ∈ D.subspace j),
        redundancyDist ℝ K D hinv 0 = 2 ∧
          redundancyDist ℝ K D hinv 1 = 1 ∧
          minDualSpectralError ℝ K F 1 = 2 := by
  intro K F
  have hF0 : F 0 = WithLp.toLp 2 ![1, 0] := rfl
  have hF1 : F 1 = WithLp.toLp 2 ![1, 0] := rfl
  have hF2 : F 2 = WithLp.toLp 2 ![0, 1] := rfl
  have hK : 0 ≤ K := diagFinTwo_nonneg (by norm_num) (by norm_num)
  let D : FiniteFrame.LinearlyConnectedDecomp ℝ (Fin 2) F := splitDecompFinThree
  have hFrame : KFrame.IsFrame ℝ K F := isFrame_of_linearlyConnectedDecomp K D
  have hsub0 : D.subspace 0 = Submodule.span ℝ {WithLp.toLp 2 ![1, 0]} := by
    rw [D.subspace_def]
    refine le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr <|
        Submodule.subset_span ⟨0, by simp [D], hF0⟩)
    rintro _ ⟨i, hi, rfl⟩; fin_cases i <;>
      [exact hF0 ▸ Submodule.subset_span rfl; exact hF1 ▸ Submodule.subset_span rfl;
        simp [D] at hi]
  have hsub1 : D.subspace 1 = Submodule.span ℝ {WithLp.toLp 2 ![0, 1]} := by
    rw [D.subspace_def]
    refine le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr <|
        Submodule.subset_span ⟨2, by simp [D], hF2⟩)
    rintro _ ⟨i, hi, rfl⟩; fin_cases i <;>
      [simp [D] at hi; simp [D] at hi; exact hF2 ▸ Submodule.subset_span rfl]
  have hK0 : ∀ x ∈ D.subspace 0, K x = (4 : ℝ) • x := fun x hx ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hsub0 ▸ hx)
    ext k; fin_cases k <;> simp [K, mul_comm]
  have hK1 : ∀ x ∈ D.subspace 1, K x = (1 : ℝ) • x := fun x hx ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hsub1 ▸ hx)
    ext k; fin_cases k <;> simp [K, mul_comm]
  have hinv : ∀ j : Fin 2, ∀ x ∈ D.subspace j, K x ∈ D.subspace j := fun j x hx ↦ by
    fin_cases j
    · rw [hK0 x hx]; exact (D.subspace 0).smul_mem 4 hx
    · rw [hK1 x hx]; exact (D.subspace 1).smul_mem 1 hx
  have hfin0 : finrank ℝ (D.subspace 0) = 1 := by
    rw [hsub0, finrank_span_singleton fun h ↦ by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num at hc]
  have hfin1 : finrank ℝ (D.subspace 1) = 1 := by
    rw [hsub1, finrank_span_singleton fun h ↦ by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; norm_num at hc]
  have hδ0 : redundancyDist ℝ K D hinv 0 = 2 := by
    have hlin : (restrictSubspaceCLM K (D.subspace 0) (hinv 0)).toLinearMap =
        (4 : ℝ) • LinearMap.id := LinearMap.ext fun y ↦ Subtype.ext (by
      change (restrictSubspaceCLM K (D.subspace 0) (hinv 0) y : _) = (4 : ℝ) • y.1
      rw [coe_restrictSubspaceCLM_apply, hK0 y.1 y.2])
    rw [redundancyDist_apply, hlin, map_smul, LinearMap.trace_id, hfin0,
      show (D.part 0).card = 2 by simp [D]]; norm_num
  have hδ1 : redundancyDist ℝ K D hinv 1 = 1 := by
    have hlin : (restrictSubspaceCLM K (D.subspace 1) (hinv 1)).toLinearMap =
        (1 : ℝ) • LinearMap.id := LinearMap.ext fun y ↦ Subtype.ext (by
      change (restrictSubspaceCLM K (D.subspace 1) (hinv 1) y : _) = (1 : ℝ) • y.1
      rw [coe_restrictSubspaceCLM_apply, hK1 y.1 y.2])
    rw [redundancyDist_apply, hlin, map_smul, LinearMap.trace_id, hfin1,
      show (D.part 1).card = 1 by simp [D]]; norm_num
  have hmin : minDualSpectralError ℝ K F 1 = 2 := by
    rw [minDualSpectralError_one_eq_sup_redundancyDist hK D hinv]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_)
      (hδ0.symm.trans_le (Finset.le_sup' (redundancyDist ℝ K D hinv) (Finset.mem_univ 0)))
    fin_cases j <;> [exact hδ0.le; exact hδ1.le.trans (by norm_num)]
  exact ⟨hK, hFrame, D, hinv, hδ0, hδ1, hmin⟩

/-- Joint non-vacuity witness for `spectrallyOptimalDual_one_canonicalKDual_of_disjoint` and
`uncountable_spectrallyOptimalDual_one_of_disjoint` on `EuclideanSpace ℝ (Fin 2)` with `ι = Fin 3`
(`N = 3 > n = 2`) and `K = diag(4, 1)`. -/
theorem spectralUncountable_witness :
    let K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.diagFinTwo 4 1
    let F : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![4, 0], WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹],
        WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹]]
    0 ≤ K ∧ KFrame.IsParseval ℝ K F ∧
      Disjoint (canonicalSpectralMaxSubspace ℝ K F) (canonicalSpectralSubSubspace ℝ K F) ∧
      LinearIndependent ℝ (fun i : canonicalSpectralMaxIndices ℝ K F ↦ F i.1) ∧
      finrank ℝ (EuclideanSpace ℝ (Fin 2)) < Fintype.card (Fin 3) ∧
      SpectrallyOptimalDual ℝ K F 1 (canonicalKDual ℝ K F) ∧
      ¬ Set.Countable {G : Fin 3 → EuclideanSpace ℝ (Fin 2) | SpectrallyOptimalDual ℝ K F 1 G} := by
  intro K F
  have hF0 : F 0 = WithLp.toLp 2 ![4, 0] := rfl
  have hF1 : F 1 = WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹] := rfl
  have hF2 : F 2 = WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹] := rfl
  have hs2 : ((Real.sqrt 2)⁻¹) ^ 2 = 2⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have hK : 0 ≤ K := diagFinTwo_nonneg (by norm_num) (by norm_num)
  have hParseval : KFrame.IsParseval ℝ K F := by
    rw [KFrame.isParseval_iff]; intro x
    rw [norm_sq_adjoint_diagFinTwo, Fin.sum_univ_three,
      show ⟪F 0, x⟫_ℝ = 4 * x 0 by rw [hF0, inner_toLp_finTwo_left]; ring,
      show ⟪F 1, x⟫_ℝ = (Real.sqrt 2)⁻¹ * x 1 by rw [hF1, inner_toLp_finTwo_left]; ring,
      show ⟪F 2, x⟫_ℝ = (Real.sqrt 2)⁻¹ * x 1 by rw [hF2, inner_toLp_finTwo_left]; ring]
    simp only [Real.norm_eq_abs, sq_abs, mul_pow, hs2]; ring
  have hin0 : ⟪canonicalKDual ℝ K F 0, F 0⟫_ℝ = 4 := by
    rw [inner_canonicalKDual_diagFinTwo (by norm_num) (by norm_num) F 0 hF0]; norm_num
  have hin1 : ⟪canonicalKDual ℝ K F 1, F 1⟫_ℝ = 2⁻¹ := by
    rw [inner_canonicalKDual_diagFinTwo (by norm_num) (by norm_num) F 1 hF1, hs2]; norm_num
  have hin2 : ⟪canonicalKDual ℝ K F 2, F 2⟫_ℝ = 2⁻¹ := by
    rw [inner_canonicalKDual_diagFinTwo (by norm_num) (by norm_num) F 2 hF2, hs2]; norm_num
  obtain ⟨_, hJ1, hJ2⟩ := canonicalSpectralMax_singleton_zero K F (by norm_num : (0 : ℝ) < 4) hin0
    fun i hi ↦ by
      fin_cases i <;> dsimp <;> [exact absurd rfl hi; rw [hin1]; rw [hin2]] <;> norm_num
  have hdisj : Disjoint (canonicalSpectralMaxSubspace ℝ K F)
      (canonicalSpectralSubSubspace ℝ K F) := by
    have hW1 : canonicalSpectralMaxSubspace ℝ K F ≤ Submodule.span ℝ {WithLp.toLp 2 ![1, 0]} := by
      rw [canonicalSpectralMaxSubspace_def, Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [hJ1, Finset.mem_coe, Finset.mem_singleton] at hi
      subst hi; rw [hF0]
      exact Submodule.mem_span_singleton.mpr ⟨4, by ext k; fin_cases k <;> simp⟩
    have hW2 : canonicalSpectralSubSubspace ℝ K F ≤ Submodule.span ℝ {WithLp.toLp 2 ![0, 1]} := by
      rw [canonicalSpectralSubSubspace_def, Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [hJ2, Finset.mem_coe, Finset.mem_erase] at hi
      fin_cases i <;> dsimp <;> [exact absurd rfl hi.1; rw [hF1]; rw [hF2]] <;>
        exact Submodule.mem_span_singleton.mpr ⟨(Real.sqrt 2)⁻¹, by ext k; fin_cases k <;> simp⟩
    rw [disjoint_iff, Submodule.eq_bot_iff]; rintro x ⟨hx1, hx2⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hW1 hx1)
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hW2 hx2)
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hb
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_zero, mul_one] at h0
    rw [← h0, zero_smul]
  have hlin : LinearIndependent ℝ (fun i : canonicalSpectralMaxIndices ℝ K F ↦ F i.1) :=
    linearIndependent_of_eq_singleton hJ1 fun h ↦ by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hF0.symm.trans h)
      norm_num at hc
  have hcard : finrank ℝ (EuclideanSpace ℝ (Fin 2)) < Fintype.card (Fin 3) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]; decide
  obtain ⟨hopt, hunc⟩ :=
    uncountable_spectrallyOptimalDual_one_of_disjoint hK hParseval hdisj hlin hcard
  exact ⟨hK, hParseval, hdisj, hlin, hcard, hopt, hunc⟩

/-- Joint non-vacuity witness for
`not_spectrallyOptimalDual_one_canonicalKDual_of_sum_smul_eq_zero` on `EuclideanSpace ℝ (Fin 2)`
with `ι = Fin 4` (`N = 4 > n = 2`) and `K = diag(4, 1)`. -/
theorem spectralNotOptimalDep_witness :
    let K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.diagFinTwo 4 1
    let F : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![2 * Real.sqrt 2, 0], WithLp.toLp 2 ![2, 0],
        WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![0, 1]]
    0 ≤ K ∧ KFrame.IsParseval ℝ K F ∧
      LinearIndependent ℝ (fun i : canonicalSpectralMaxIndices ℝ K F ↦ F i.1) ∧
      (∃ d : Fin 4 → ℝ,
        (∀ i ∈ canonicalSpectralMaxIndices ℝ K F, d i ≠ 0) ∧ ∑ i : Fin 4, d i • F i = 0) ∧
      ¬ SpectrallyOptimalDual ℝ K F 1 (canonicalKDual ℝ K F) := by
  intro K F
  have hF0 : F 0 = WithLp.toLp 2 ![2 * Real.sqrt 2, 0] := rfl
  have hF1 : F 1 = WithLp.toLp 2 ![2, 0] := rfl
  have hF2 : F 2 = WithLp.toLp 2 ![2, 0] := rfl
  have hF3 : F 3 = WithLp.toLp 2 ![0, 1] := rfl
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hK : 0 ≤ K := diagFinTwo_nonneg (by norm_num) (by norm_num)
  have hParseval : KFrame.IsParseval ℝ K F := by
    rw [KFrame.isParseval_iff]; intro x
    rw [norm_sq_adjoint_diagFinTwo, Fin.sum_univ_four,
      show ⟪F 0, x⟫_ℝ = 2 * Real.sqrt 2 * x 0 by rw [hF0, inner_toLp_finTwo_left]; ring,
      show ⟪F 1, x⟫_ℝ = 2 * x 0 by rw [hF1, inner_toLp_finTwo_left]; ring,
      show ⟪F 2, x⟫_ℝ = 2 * x 0 by rw [hF2, inner_toLp_finTwo_left]; ring,
      show ⟪F 3, x⟫_ℝ = x 1 by rw [hF3, inner_toLp_finTwo_left]; ring]
    simp only [Real.norm_eq_abs, sq_abs, mul_pow]
    nlinarith [hs2_sq, sq_nonneg (x 0)]
  have hin0 : ⟪canonicalKDual ℝ K F 0, F 0⟫_ℝ = 2 := by
    rw [inner_canonicalKDual_diagFinTwo (by norm_num) (by norm_num) F 0 hF0, mul_pow, hs2_sq]
    norm_num
  have hin1 : ⟪canonicalKDual ℝ K F 1, F 1⟫_ℝ = 1 := by
    rw [inner_canonicalKDual_diagFinTwo (by norm_num) (by norm_num) F 1 hF1]; norm_num
  have hin2 : ⟪canonicalKDual ℝ K F 2, F 2⟫_ℝ = 1 := by
    rw [inner_canonicalKDual_diagFinTwo (by norm_num) (by norm_num) F 2 hF2]; norm_num
  have hin3 : ⟪canonicalKDual ℝ K F 3, F 3⟫_ℝ = 1 := by
    rw [inner_canonicalKDual_diagFinTwo (by norm_num) (by norm_num) F 3 hF3]; norm_num
  obtain ⟨_, hJ1, _⟩ := canonicalSpectralMax_singleton_zero K F (by norm_num : (0 : ℝ) < 2) hin0
    fun i hi ↦ by
      fin_cases i <;> dsimp <;>
        [exact absurd rfl hi; rw [hin1]; rw [hin2]; rw [hin3]] <;> norm_num
  have hlin : LinearIndependent ℝ (fun i : canonicalSpectralMaxIndices ℝ K F ↦ F i.1) :=
    linearIndependent_of_eq_singleton hJ1 fun h ↦ by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hF0.symm.trans h)
      have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      simp only [Matrix.cons_val_zero, PiLp.zero_apply] at hc; linarith
  have hdep : ∃ d : Fin 4 → ℝ,
      (∀ i ∈ canonicalSpectralMaxIndices ℝ K F, d i ≠ 0) ∧ ∑ i : Fin 4, d i • F i = 0 := by
    let d : Fin 4 → ℝ := ![2, -Real.sqrt 2, -Real.sqrt 2, 0]
    refine ⟨d, fun i hi ↦ ?_, ?_⟩
    · rw [hJ1, Finset.mem_singleton] at hi; subst hi; simp [d]
    · rw [Fin.sum_univ_four, show d 0 = 2 from rfl, show d 1 = -Real.sqrt 2 from rfl,
        show d 2 = -Real.sqrt 2 from rfl, show d 3 = 0 from rfl, hF0, hF1, hF2, hF3]
      ext k; revert k; rw [Fin.forall_fin_two]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, PiLp.zero_apply]; constructor <;> ring
  exact ⟨hK, hParseval, hlin, hdep,
    not_spectrallyOptimalDual_one_canonicalKDual_of_sum_smul_eq_zero hK hParseval hlin hdep⟩

/-- Intended-domain non-vacuity witness for `spectralError_two_eq_of_offDiag_nonneg_real` on
`EuclideanSpace ℝ (Fin 2)` with explicit frame operator
`K x = ⟪G 0, x⟫_ℝ • F 0 + ⟪G 1, x⟫_ℝ • F 1` satisfying `KFrame.IsFrame ℝ K F` and
`KFrame.IsDual ℝ K F G` (`c = 2 > 0`, `|Δ| = 1`, `r_1 = 2`, `secondSpectralDiag = 1`, `r_2 = 3`).
-/
theorem singleMaxPosOffDiag_isDual_witness :
    let F : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![0, 1]]
    let G : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, 1]]
    let K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      InnerProductSpace.rankOne ℝ (F 0) (G 0) + InnerProductSpace.rankOne ℝ (F 1) (G 1)
    KFrame.IsFrame ℝ K F ∧ KFrame.IsDual ℝ K F G ∧
      (∀ i : Fin 2, 0 ≤ ⟪G i, F i⟫_ℝ) ∧
      (∀ i j : Fin 2, i ≠ j → ⟪G i, F j⟫_ℝ * ⟪G j, F i⟫_ℝ = 2) ∧
      (spectralMaxDiagIndices ℝ F G).card = 1 ∧
      spectralError ℝ 1 F G = 2 ∧
      secondSpectralDiag ℝ F G = 1 ∧
      spectralError ℝ 2 F G = 3 := by
  intro F G K
  have hF0 : F 0 = WithLp.toLp 2 ![2, 0] := rfl
  have hF1 : F 1 = WithLp.toLp 2 ![0, 1] := rfl
  have hG0 : G 0 = WithLp.toLp 2 ![1, 1] := rfl
  have hG1 : G 1 = WithLp.toLp 2 ![1, 1] := rfl
  have hdual : KFrame.IsDual ℝ K F G := fun x ↦ by
    rw [Fin.sum_univ_two]
    simp [K, InnerProductSpace.rankOne_apply]
  have hFrame : KFrame.IsFrame ℝ K F := hdual.isFrame
  have hd0 : ⟪G 0, F 0⟫_ℝ = 2 := by
    simp [hF0, hG0, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hd1 : ⟪G 1, F 1⟫_ℝ = 1 := by
    simp [hF1, hG1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hdiag : ∀ i : Fin 2, 0 ≤ ⟪G i, F i⟫_ℝ := fun i ↦ by
    fin_cases i <;> dsimp <;> [linarith [hd0]; linarith [hd1]]
  have hoff : ∀ i j : Fin 2, i ≠ j → ⟪G i, F j⟫_ℝ * ⟪G j, F i⟫_ℝ = 2 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      simp [hF0, hF1, hG0, hG1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]
  have hr1 : spectralError ℝ 1 F G = 2 := by
    rw [spectralError_one_eq_sup']
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> simp [hd0, hd1]
    · exact le_trans (by simp [hd0])
        (Finset.le_sup' (fun i : Fin 2 ↦ ‖⟪G i, F i⟫_ℝ‖) (Finset.mem_univ (0 : Fin 2)))
  have hΔ : spectralMaxDiagIndices ℝ F G = {0} := by
    ext i
    fin_cases i <;>
      simp [mem_spectralMaxDiagIndices_iff, hr1, real_inner_comm, hd0, hd1]
  have hcard : (spectralMaxDiagIndices ℝ F G).card = 1 := by rw [hΔ, Finset.card_singleton]
  have hd2 : secondSpectralDiag ℝ F G = 1 := by
    have hsdiff : Finset.univ \ spectralMaxDiagIndices ℝ F G = ({1} : Finset (Fin 2)) := by
      ext i; rw [hΔ]; fin_cases i <;> simp
    rw [secondSpectralDiag_eq_sup' (by rw [hsdiff]; exact Finset.singleton_nonempty 1)]
    simp [hsdiff, real_inner_comm, hd1]
  have hr2 : spectralError ℝ 2 F G = 3 := by
    rw [spectralError_two_eq_of_offDiag_nonneg_real (by decide) hdiag hoff (by norm_num),
      ite_eq_left ⟨by norm_num, hcard⟩, hr1, hd2]
    norm_num
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  exact ⟨hFrame, hdual, hdiag, hoff, hcard, hr1, hd2, hr2⟩

/-- Branch witness for `minDualSpectralError_two_eq_of_isTwoUniformDual` when
`LinearMap.trace ℝ _ K.toLinearMap < 0` and `0 < c`, using `K = -1`, `F = mercedesBenzFinThree`,
and `G = -mercedesBenzFinThree`. -/
theorem negTracePosOffDiagTwoUniform_witness :
    let K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := -1
    let F : Fin 3 → EuclideanSpace ℝ (Fin 2) := mercedesBenzFinThree
    let G : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ -mercedesBenzFinThree i
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) K.toLinearMap < 0 ∧
      IsTwoUniformDual ℝ K F G ∧
      (∀ i j : Fin 3, i ≠ j → ⟪G j, F i⟫_ℝ * ⟪G i, F j⟫_ℝ = 1 / 9) ∧
      minDualSpectralError ℝ K F 1 = 2 / 3 ∧
      minDualSpectralError ℝ K F 2 = 1 := by
  intro K F G
  have h2u_pos : IsTwoUniformDualPair ℝ
      (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) F F :=
    isTwoUniformDualPair_mercedesBenzFinThree
  have h1u_pos : IsOneUniformDualPair ℝ
      (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) F F :=
    (isTwoUniformDualPair_iff.mp h2u_pos).1
  have hdual_pos : KFrame.IsDual ℝ
      (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) F F :=
    (isOneUniformDualPair_iff.mp h1u_pos).1.1
  have htr_id : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearMap = 2 := by
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) LinearMap.id = 2
    rw [LinearMap.trace_id, finrank_euclideanSpace_fin]; norm_num
  have htrK : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) K.toLinearMap = -2 := by
    have hK_neg : K.toLinearMap = -LinearMap.id := by
      ext x; simp [K]
    rw [hK_neg, map_neg, LinearMap.trace_id, finrank_euclideanSpace_fin]; norm_num
  have htrKK : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (K ∘L K).toLinearMap = 2 := by
    have hKK : K ∘L K = 1 := by ext x; simp [K]
    rw [hKK, htr_id]
  have htr_neg : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) K.toLinearMap < 0 := by
    rw [htrK]; norm_num
  have hdualK : KFrame.IsDual ℝ K F G := fun x ↦ by
    have hsum : (∑ i : Fin 3, ⟪G i, x⟫_ℝ • F i) = -∑ i : Fin 3, ⟪F i, x⟫_ℝ • F i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ⟪-F i, x⟫_ℝ • F i = -(⟪F i, x⟫_ℝ • F i)
      rw [inner_neg_left, neg_smul]
    rw [hsum, hdual_pos x]
    simp [K]
  have hdiag_pos : ∀ i : Fin 3, ⟪F i, F i⟫_ℝ = 2 / 3 := fun i ↦ by
    rw [h1u_pos.inner_eq_trace_div_card i, htr_id, Fintype.card_fin]; norm_num
  have h1uK : IsOneUniformDual ℝ K F G :=
    isOneUniformDual_iff.mpr ⟨hdualK, -(2 / 3), fun i ↦ by
      change ⟪-F i, F i⟫_ℝ = -(2 / 3)
      rw [inner_neg_left, hdiag_pos i]⟩
  have h2u_pos_dual : IsTwoUniformDual ℝ
      (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) F F :=
    isTwoUniformDualPair_iff_isTwoUniformDual.mp h2u_pos
  have hoff : ∀ i j : Fin 3, i ≠ j → ⟪G j, F i⟫_ℝ * ⟪G i, F j⟫_ℝ = 1 / 9 := fun i j hij ↦ by
    have hpos_off := h2u_pos_dual.offDiag_inner_mul_inner_eq (by decide) hij
    rw [htr_id, show ((1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ∘L 1) = 1 by
      ext x; simp, htr_id, Fintype.card_fin] at hpos_off
    norm_num at hpos_off
    change ⟪-F j, F i⟫_ℝ * ⟪-F i, F j⟫_ℝ = 1 / 9
    simp only [inner_neg_left, neg_mul_neg]
    exact hpos_off
  have h2uK : IsTwoUniformDual ℝ K F G :=
    isTwoUniformDual_iff.mpr ⟨h1uK, 1 / 9, hoff⟩
  have hmin := minDualSpectralError_two_eq_of_isTwoUniformDual
    (by decide : 2 ≤ Fintype.card (Fin 3)) h2uK
  rw [htrK, htrKK, Fintype.card_fin] at hmin
  norm_num at hmin
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hmin
  norm_num at hmin
  exact ⟨htr_neg, h2uK, hoff, hmin.1, hmin.2.1.trans hmin.2.2⟩

end JointWitnesses

end Papers.arxiv_2508_01964

end

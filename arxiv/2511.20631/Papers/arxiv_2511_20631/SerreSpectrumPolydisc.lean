module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, Ángel Morán
   Ledezma, "Hearing the Serre invariant of a compact $p$-adic analytic manifold",
   arXiv:2511.20631, https://arxiv.org/abs/2511.20631, DOI: https://doi.org/10.1002/mana.70232.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2511_20631.SerreSpectrumCore

/-!
# Concrete Equalising Atlas and Kozyrev Wavelets on Disjoint Polydiscs

Constructs `disjointPolydiscEqualisingAtlas`, `disjointPolydiscNestedAnnulusDecomposition`, and
`disjointPolydiscIsKozyrevWavelet` on `DisjointPolydisc K r n` ($r \ge 1$) for `arXiv:2511.20631`.
-/

public section

open Filter MeasureTheory Measure Set Topology ValuativeRel OpenPartialHomeomorph
open scoped BigOperators ENNReal Manifold NNReal Pointwise WithZero

namespace Papers.arxiv_2511_20631

open PaperLib

/-! ### 2. Concrete Instantiation and Joint Non-Vacuity on `DisjointPolydisc K r n` -/

section DisjointPolydiscWavelets

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

omit [MeasurableSpace K] [BorelSpace K] in
/-- Coordinate balls of depth `m ≥ 0` centered at `a ∈ 𝒪_K^n` lie inside `coordBall K n 0 0`. -/
theorem coordBall_subset_zero_zero {n : ℕ} {a : Fin n → K} (ha : a ∈ coordBall K n 0 0)
    {m : ℤ} (hm : 0 ≤ m) :
    coordBall K n a m ⊆ coordBall K n 0 0 := by
  intro z hz i
  have h1 : z i - a i ∈ UnitaryDoubling.valBall K 0 :=
    coordBall_antitone K n a hm hz i
  have h2 : a i - 0 ∈ UnitaryDoubling.valBall K 0 := ha i
  simpa using UnitaryDoubling.add_mem_valBall h1 h2

omit [MeasurableSpace K] [BorelSpace K] in
/-- When `a ∈ coordBall K n 0 0`, `coordBall K n a 0 = coordBall K n 0 0` by the ultrametric
triangle inequality. -/
theorem coordBall_zero_eq_of_mem {n : ℕ} {a : Fin n → K} (ha : a ∈ coordBall K n 0 0) :
    coordBall K n a 0 = coordBall K n 0 0 := by
  refine Subset.antisymm (coordBall_subset_zero_zero K ha le_rfl) fun z hz i ↦ ?_
  have h1 : z i - 0 ∈ UnitaryDoubling.valBall K 0 := hz i
  have h2 : -(a i - 0) ∈ UnitaryDoubling.valBall K 0 := UnitaryDoubling.neg_mem_valBall (ha i)
  simpa [sub_eq_add_neg] using UnitaryDoubling.add_mem_valBall h1 h2

omit [MeasurableSpace K] [BorelSpace K] in
/-- Evaluating `(disjointPolydiscChart K r n i).symm` at `0` recovers `(i, 0)`. -/
theorem disjointPolydiscChart_symm_zero (r n : ℕ) (i : Fin r) :
    (disjointPolydiscChart K r n i).symm 0 = (i, (0 : Fin n → 𝒪[K])) := by
  have h0 : disjointPolydiscChart K r n i (i, (0 : Fin n → 𝒪[K])) = 0 :=
    funext fun k ↦ disjointPolydiscChart_apply K r n i (i, 0) k
  rw [← h0]
  exact (disjointPolydiscChart K r n i).left_inv (by rw [disjointPolydiscChart_source]; rfl)

/-- The canonical finite equalising atlas on `DisjointPolydisc K r n` ($r \ge 1$) given by the `r`
disjoint unit polydisc charts (`Section 3`, lines 339–351). -/
@[expose]
noncomputable def disjointPolydiscEqualisingAtlas (r n : ℕ) (hr : 1 ≤ r) :
    @EqualisingAtlas K _ _ _ _ _ _ n (DisjointPolydisc K r n) _ _
      (disjointPolydiscChartedSpace K r n) (disjointPolydisc_hasGroupoid K r n)
      (disjointPolydiscTopForm K r n) (disjointPolydiscVolumeMeasure K r n) := by
  let _ : ChartedSpace (Fin n → K) (DisjointPolydisc K r n) :=
    disjointPolydiscChartedSpace K r n
  let _ : HasGroupoid (DisjointPolydisc K r n) (analyticGroupoid K n) :=
    disjointPolydisc_hasGroupoid K r n
  let instNE : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (by omega)
  refine
    { Index := Fin r
      fintypeIndex := inferInstance
      nonemptyIndex := instNE
      chart := disjointPolydiscChart K r n
      chart_mem_atlas := fun i ↦ ⟨i, rfl⟩
      iUnion_source := ?_
      distinct_sources := fun i j hij ↦ ?_
      equalising_depth := 0
      equalising := fun i j a m _ hsub himg ↦ ?_
      coeff_abs_const_on_ball := fun i a m _ _ ↦ ⟨0, fun z _ ↦ by simp⟩ }
  · ext p
    simp only [mem_iUnion, mem_univ, iff_true, disjointPolydiscChart_source]
    exact ⟨p.1, rfl⟩
  · have hmem : (i, (0 : Fin n → 𝒪[K])) ∈ (disjointPolydiscChart K r n i).source := by
      rw [disjointPolydiscChart_source]; rfl
    rw [hij, disjointPolydiscChart_source] at hmem
    exact hmem
  · have hij : i = j := by
      have hmem : (disjointPolydiscChart K r n i).symm a ∈
          (disjointPolydiscChart K r n j).source :=
        himg (mem_image_of_mem _ (self_mem_coordBall K n a m))
      have h1 : ((disjointPolydiscChart K r n i).symm a).1 = i :=
        disjointPolydiscChart_symm_fst K r n i a
      have h2 : ((disjointPolydiscChart K r n i).symm a).1 = j := by
        rw [disjointPolydiscChart_source] at hmem; exact hmem
      exact h1.symm.trans h2
    subst hij
    refine ⟨a, ?_⟩
    ext z
    simp only [mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rwa [(disjointPolydiscChart K r n i).right_inv (hsub hw)]
    · intro hz
      exact ⟨(disjointPolydiscChart K r n i).symm z, ⟨z, hz, rfl⟩,
        (disjointPolydiscChart K r n i).right_inv (hsub hz)⟩

local instance instSecondCountableTopologyValuationSubring : SecondCountableTopology 𝒪[K] :=
  inferInstanceAs (SecondCountableTopology {x : K // x ∈ (𝒪[K] : Set K)})

theorem disjointPolydiscEqualisingAtlas_chart (r n : ℕ) (hr : 1 ≤ r) (i : Fin r) :
    let _ : ChartedSpace (Fin n → K) (DisjointPolydisc K r n) :=
      disjointPolydiscChartedSpace K r n
    let _ : HasGroupoid (DisjointPolydisc K r n) (analyticGroupoid K n) :=
      disjointPolydisc_hasGroupoid K r n
    (disjointPolydiscEqualisingAtlas K r n hr).chart i = disjointPolydiscChart K r n i :=
  rfl

/-- The chart sources of `disjointPolydiscEqualisingAtlas K r n hr` are pairwise disjoint. -/
theorem disjointPolydiscEqualisingAtlas_pairwiseDisjoint (r n : ℕ) (hr : 1 ≤ r) :
    let _ : ChartedSpace (Fin n → K) (DisjointPolydisc K r n) :=
      disjointPolydiscChartedSpace K r n
    let _ : HasGroupoid (DisjointPolydisc K r n) (analyticGroupoid K n) :=
      disjointPolydisc_hasGroupoid K r n
    Pairwise (Function.onFun Disjoint fun i : (disjointPolydiscEqualisingAtlas K r n hr).Index ↦
      ((disjointPolydiscEqualisingAtlas K r n hr).chart i).source) := by
  intro _ _ i j hij
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro p hpi hpj
  have hi : p.1 = i :=
    Eq.mp (congrArg (p ∈ ·) (disjointPolydiscChart_source K r n (i : Fin r))) hpi
  have hj : p.1 = j :=
    Eq.mp (congrArg (p ∈ ·) (disjointPolydiscChart_source K r n (j : Fin r))) hpj
  exact hij (hi.symm.trans hj)

/-- Pushforward of `kozyrevWaveletFn K n χ c d ϖ a j` onto the `i`-th polydisc of
`DisjointPolydisc K r n` (`0` on all other components `i' ≠ i`). -/
@[expose]
noncomputable def disjointPolydiscWaveletFn (r n : ℕ) (χ : AddChar K ℂ) (c d : ℤ) (ϖ : Kˣ)
    (i : Fin r) (a : Fin n → K) (j : Fin n → 𝓀[K]) (p : DisjointPolydisc K r n) : ℂ :=
  if p.1 = i then
    kozyrevWaveletFn K n χ c d ϖ a j (disjointPolydiscChart K r n i p)
  else 0

/-- `disjointPolydiscWaveletFn` is locally constant on `DisjointPolydisc K r n`. -/
theorem isLocallyConstant_disjointPolydiscWaveletFn {r n : ℕ} {χ : AddChar K ℂ} {c : ℤ}
    (hc : ∀ y ∈ UnitaryDoubling.valBall K c, χ y = 1)
    (d : ℤ) {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (i : Fin r) (a : Fin n → K) (j : Fin n → 𝓀[K]) :
    IsLocallyConstant (disjointPolydiscWaveletFn K r n χ c d ϖ i a j) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro p
  by_cases hpi : p.1 = i
  · have hopen : IsOpen {q : DisjointPolydisc K r n | q.1 = i} :=
      (isOpen_discrete {i}).preimage continuous_fst
    have hcont_chart : Continuous (disjointPolydiscChart K r n i) :=
      continuous_pi fun k ↦ (continuous_subtype_val.comp
        ((continuous_apply k).comp continuous_snd)).congr
        fun q ↦ (disjointPolydiscChart_apply K r n i q k).symm
    have hloc := (isLocallyConstant_kozyrevWaveletFn K hc d hϖ a j).isOpen_fiber
      (kozyrevWaveletFn K n χ c d ϖ a j (disjointPolydiscChart K r n i p))
    filter_upwards [(hopen.inter (hloc.preimage hcont_chart)).mem_nhds ⟨hpi, rfl⟩] with q hq
    have hqi : q.1 = i := hq.1
    simp only [disjointPolydiscWaveletFn, hpi, hqi, ↓reduceIte]
    exact hq.2
  · have hopen : IsOpen {q : DisjointPolydisc K r n | q.1 ≠ i} :=
      (isOpen_discrete ({i}ᶜ)).preimage continuous_fst
    filter_upwards [hopen.mem_nhds hpi] with q hq
    simp [disjointPolydiscWaveletFn, hpi, hq]

/-- Packaged `LocallyConstant (DisjointPolydisc K r n) ℂ` wavelet on `DisjointPolydisc K r n`. -/
@[expose]
noncomputable def disjointPolydiscWavelet {r n : ℕ} {χ : AddChar K ℂ} {c : ℤ}
    (hc : ∀ y ∈ UnitaryDoubling.valBall K c, χ y = 1)
    (d : ℤ) {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (i : Fin r) (a : Fin n → K) (j : Fin n → 𝓀[K]) :
    LocallyConstant (DisjointPolydisc K r n) ℂ :=
  ⟨disjointPolydiscWaveletFn K r n χ c d ϖ i a j,
    isLocallyConstant_disjointPolydiscWaveletFn K hc d hϖ i a j⟩

/-- On `DisjointPolydisc K r n`, any two points in the same polydisc component `i` lie in the
common atlas ball `{p | p.1 = i}` of depth `0`, whereas points in distinct components share no
atlas ball. -/
theorem disjointPolydisc_commonBallExists_iff (r n : ℕ) (hr : 1 ≤ r)
    (p q : DisjointPolydisc K r n) :
    @CommonBallExists K _ _ _ _ _ _ n (DisjointPolydisc K r n) _ _
      (disjointPolydiscChartedSpace K r n) (disjointPolydisc_hasGroupoid K r n)
      (disjointPolydiscTopForm K r n) (disjointPolydiscVolumeMeasure K r n)
      (disjointPolydiscEqualisingAtlas K r n hr) p q ↔ p.1 = q.1 := by
  let _ : ChartedSpace (Fin n → K) (DisjointPolydisc K r n) :=
    disjointPolydiscChartedSpace K r n
  let _ : HasGroupoid (DisjointPolydisc K r n) (analyticGroupoid K n) :=
    disjointPolydisc_hasGroupoid K r n
  refine ⟨?_, ?_⟩
  · rintro ⟨m, B, ⟨_, i, a, _hsub, rfl⟩, ⟨zp, _hzp, rfl⟩, ⟨zq, _hzq, rfl⟩⟩
    exact (disjointPolydiscChart_symm_fst K r n i zp).trans
      (disjointPolydiscChart_symm_fst K r n i zq).symm
  · intro hpq
    refine ⟨0, (disjointPolydiscChart K r n p.1).symm '' coordBall K n 0 0,
      ⟨le_rfl, p.1, 0,
        by rw [disjointPolydiscEqualisingAtlas_chart, disjointPolydiscChart_target], rfl⟩,
      ?_, ?_⟩
    · refine ⟨disjointPolydiscChart K r n p.1 p, ?_, (disjointPolydiscChart K r n p.1).left_inv
          (by rw [disjointPolydiscChart_source]; rfl)⟩
      simp only [coordBall_zero_zero, Set.mem_ofPred_eq, disjointPolydiscChart_apply]
      exact fun k ↦ (p.2 k).2
    · refine ⟨disjointPolydiscChart K r n p.1 q, ?_, (disjointPolydiscChart K r n p.1).left_inv
          (by rw [disjointPolydiscChart_source]; exact hpq.symm)⟩
      simp only [coordBall_zero_zero, Set.mem_ofPred_eq, disjointPolydiscChart_apply]
      exact fun k ↦ (q.2 k).2

/-- The largest atlas ball $U((i_0, 0))$ around `(i₀, 0)` in `DisjointPolydisc K r n` is the
entire `i₀`-th polydisc component. -/
theorem disjointPolydisc_largestBall_eq (r n : ℕ) (hr : 1 ≤ r) (i₀ : Fin r) :
    let _ : ChartedSpace (Fin n → K) (DisjointPolydisc K r n) :=
      disjointPolydiscChartedSpace K r n
    let _ : HasGroupoid (DisjointPolydisc K r n) (analyticGroupoid K n) :=
      disjointPolydisc_hasGroupoid K r n
    largestBall K (disjointPolydiscEqualisingAtlas K r n hr)
      ((i₀, (0 : Fin n → 𝒪[K])) : DisjointPolydisc K r n) =
      (disjointPolydiscChart K r n i₀).symm '' coordBall K n 0 0 := by
  let _ : ChartedSpace (Fin n → K) (DisjointPolydisc K r n) :=
    disjointPolydiscChartedSpace K r n
  let _ : HasGroupoid (DisjointPolydisc K r n) (analyticGroupoid K n) :=
    disjointPolydisc_hasGroupoid K r n
  refine Subset.antisymm (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · rw [mem_largestBall_iff] at hp
    obtain ⟨B, m, ⟨_, i, a, hsub, rfl⟩, ⟨zx, _hzx, hzx_eq⟩, ⟨zp, hzp, rfl⟩⟩ := hp
    have hi : (i : Fin r) = i₀ :=
      (disjointPolydiscChart_symm_fst K r n (i : Fin r) zx).symm.trans (congrArg Prod.fst hzx_eq)
    subst hi
    exact ⟨zp, Eq.mp (congrArg (zp ∈ ·) (disjointPolydiscChart_target K r n (i : Fin r)))
      (hsub hzp), rfl⟩
  · rw [mem_largestBall_iff]
    refine ⟨(disjointPolydiscChart K r n i₀).symm '' coordBall K n 0 0, 0,
      ⟨le_rfl, i₀, 0,
        by rw [disjointPolydiscEqualisingAtlas_chart, disjointPolydiscChart_target], rfl⟩,
      ⟨0, self_mem_coordBall K n 0 0, disjointPolydiscChart_symm_zero K r n i₀⟩, hp⟩

/-- `largestBall` around `(i₀, 0)` in `DisjointPolydisc K r n` is an atlas ball of depth `0`. -/
theorem disjointPolydisc_largestBall_isAtlasBall (r n : ℕ) (hr : 1 ≤ r) (i₀ : Fin r) :
    let _ : ChartedSpace (Fin n → K) (DisjointPolydisc K r n) :=
      disjointPolydiscChartedSpace K r n
    let _ : HasGroupoid (DisjointPolydisc K r n) (analyticGroupoid K n) :=
      disjointPolydisc_hasGroupoid K r n
    IsAtlasBall K (disjointPolydiscEqualisingAtlas K r n hr)
      (largestBall K (disjointPolydiscEqualisingAtlas K r n hr)
        ((i₀, (0 : Fin n → 𝒪[K])) : DisjointPolydisc K r n)) 0 :=
  (disjointPolydisc_largestBall_eq K r n hr i₀) ▸
    ⟨le_rfl, i₀, 0,
      by rw [disjointPolydiscEqualisingAtlas_chart, disjointPolydiscChart_target], rfl⟩

/-- For $z \in S_k(0)$ ($k \ge 0$), the point join `(i₀, 0) ∧ φ_{i₀}⁻¹(z)` in
`DisjointPolydisc K r n` is the chart image of `coordBall K n 0 k`. -/
theorem disjointPolydisc_pointJoin_eq_of_mem_coordSphere (r n : ℕ) (hr : 1 ≤ r)
    (i₀ : Fin r) {k : ℤ} (hk0 : 0 ≤ k) {z : Fin n → K} (hz : z ∈ coordSphere K n 0 k) :
    let _ : ChartedSpace (Fin n → K) (DisjointPolydisc K r n) :=
      disjointPolydiscChartedSpace K r n
    let _ : HasGroupoid (DisjointPolydisc K r n) (analyticGroupoid K n) :=
      disjointPolydisc_hasGroupoid K r n
    pointJoin K (disjointPolydiscEqualisingAtlas K r n hr)
      ((i₀, (0 : Fin n → 𝒪[K])) : DisjointPolydisc K r n)
      ((disjointPolydiscChart K r n i₀).symm z) =
      (disjointPolydiscChart K r n i₀).symm '' coordBall K n 0 k := by
  let _ : ChartedSpace (Fin n → K) (DisjointPolydisc K r n) :=
    disjointPolydiscChartedSpace K r n
  let _ : HasGroupoid (DisjointPolydisc K r n) (analyticGroupoid K n) :=
    disjointPolydisc_hasGroupoid K r n
  have hz0 : z ∈ coordBall K n 0 0 := coordBall_antitone K n 0 hk0 ((mem_coordSphere_iff K).mp hz).1
  refine Subset.antisymm (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · rw [mem_pointJoin_iff] at hp
    refine hp _ k ⟨hk0, i₀, 0, ?_, rfl⟩
      ⟨0, self_mem_coordBall K n 0 k, disjointPolydiscChart_symm_zero K r n i₀⟩
      ⟨z, ((mem_coordSphere_iff K).mp hz).1, rfl⟩
    rw [disjointPolydiscEqualisingAtlas_chart, disjointPolydiscChart_target]
    exact coordBall_antitone K n 0 hk0
  · rw [mem_pointJoin_iff]
    rintro B m ⟨_, i, a, hsub, rfl⟩ ⟨zx, hzx_ball, hzx_eq⟩ ⟨zy, hzy_ball, hzy_eq⟩
    have hi : (i : Fin r) = i₀ :=
      (disjointPolydiscChart_symm_fst K r n (i : Fin r) zx).symm.trans (congrArg Prod.fst hzx_eq)
    subst hi
    have hzx0 : zx = 0 := by
      ext j
      have hxj : (((disjointPolydiscChart K r n (i : Fin r)).symm zx).2 j : K) = 0 :=
        congrArg (fun q : DisjointPolydisc K r n ↦ (q.2 j : K)) hzx_eq
      have hmem : zx ∈ coordBall K n 0 0 :=
        Eq.mp (congrArg (zx ∈ ·) (disjointPolydiscChart_target K r n (i : Fin r))) (hsub hzx_ball)
      rwa [disjointPolydiscChart_symm_snd_of_mem K r n (i : Fin r) hmem j] at hxj
    have h0_ball : (0 : Fin n → K) ∈ coordBall K n a m := hzx0 ▸ hzx_ball
    have hzy_eq_z : zy = z := by
      ext j
      have hyj : (((disjointPolydiscChart K r n (i : Fin r)).symm zy).2 j : K) =
          (((disjointPolydiscChart K r n (i : Fin r)).symm z).2 j : K) :=
        congrArg (fun q : DisjointPolydisc K r n ↦ (q.2 j : K)) hzy_eq
      have hmem : zy ∈ coordBall K n 0 0 :=
        Eq.mp (congrArg (zy ∈ ·) (disjointPolydiscChart_target K r n (i : Fin r))) (hsub hzy_ball)
      rwa [disjointPolydiscChart_symm_snd_of_mem K r n (i : Fin r) hmem j,
        disjointPolydiscChart_symm_snd_of_mem K r n (i : Fin r) hz0 j] at hyj
    have hz_ball : z ∈ coordBall K n a m := hzy_eq_z ▸ hzy_ball
    have hm_le : m ≤ k := by
      by_contra! hm_gt
      have hm1 : k + 1 ≤ m := by omega
      apply ((mem_coordSphere_iff K).mp hz).2
      intro j
      have hw1 : z j - a j ∈ UnitaryDoubling.valBall K (k + 1) :=
        coordBall_antitone K n a hm1 hz_ball j
      have h0j : (0 : Fin n → K) j - a j ∈ UnitaryDoubling.valBall K (k + 1) :=
        coordBall_antitone K n a hm1 h0_ball j
      have ha_in : a j - 0 ∈ UnitaryDoubling.valBall K (k + 1) := by
        simpa using UnitaryDoubling.neg_mem_valBall h0j
      simpa using UnitaryDoubling.add_mem_valBall hw1 ha_in
    obtain ⟨w, hw, rfl⟩ := hp
    refine ⟨w, ?_, rfl⟩
    have hsub_ball : coordBall K n 0 k ⊆ coordBall K n a m := fun u hu j ↦ by
      have hu1 : u j - a j = (u j - 0) + (0 - a j) := by ring
      rw [hu1]
      exact UnitaryDoubling.add_mem_valBall (coordBall_antitone K n 0 hm_le hu j) (h0_ball j)
    exact hsub_ball hw

/-- Concrete instantiation of `HasNestedAnnulusDecomposition` on `DisjointPolydisc K r n`
($r \ge 1$) around `x₀ = (i₀, 0)` with inner ball $B_d(0)$ ($d \in \mathbb{N}$). -/
@[expose]
noncomputable def disjointPolydiscNestedAnnulusDecomposition (r n : ℕ) (hr : 1 ≤ r)
    (i₀ : Fin r) (d : ℕ) :
    let _ : ChartedSpace (Fin n → K) (DisjointPolydisc K r n) :=
      disjointPolydiscChartedSpace K r n
    let _ : HasGroupoid (DisjointPolydisc K r n) (analyticGroupoid K n) :=
      disjointPolydisc_hasGroupoid K r n
    HasNestedAnnulusDecomposition K (disjointPolydiscEqualisingAtlas K r n hr)
      ((i₀, (0 : Fin n → 𝒪[K])) : DisjointPolydisc K r n)
      ((disjointPolydiscChart K r n i₀).symm '' coordBall K n 0 (d : ℤ)) := by
  let _ : ChartedSpace (Fin n → K) (DisjointPolydisc K r n) :=
    disjointPolydiscChartedSpace K r n
  let _ : HasGroupoid (DisjointPolydisc K r n) (analyticGroupoid K n) :=
    disjointPolydisc_hasGroupoid K r n
  have hU : largestBall K (disjointPolydiscEqualisingAtlas K r n hr)
      ((i₀, (0 : Fin n → 𝒪[K])) : DisjointPolydisc K r n) =
      (disjointPolydiscChart K r n i₀).symm '' coordBall K n 0 0 :=
    disjointPolydisc_largestBall_eq K r n hr i₀
  let hball : ∀ m : ℤ, 0 ≤ m → IsAtlasBall K (disjointPolydiscEqualisingAtlas K r n hr)
      ((disjointPolydiscChart K r n i₀).symm '' coordBall K n 0 m) m := fun m hm ↦
    ⟨hm, i₀, 0, (disjointPolydiscChart_target K r n i₀).symm ▸ coordBall_antitone K n 0 hm, rfl⟩
  have hinj_ball : ∀ {k₁ k₂ : ℤ} {z₁ z₂ : Fin n → K}, 0 ≤ k₁ → 0 ≤ k₂ →
      z₁ ∈ coordBall K n 0 k₁ → z₂ ∈ coordBall K n 0 k₂ →
      (disjointPolydiscChart K r n i₀).symm z₁ = (disjointPolydiscChart K r n i₀).symm z₂ →
      z₁ = z₂ := by
    intro k₁ k₂ z₁ z₂ hk₁ hk₂ hz₁ hz₂ heq
    have h1 := congrArg (disjointPolydiscChart K r n i₀) heq
    rwa [(disjointPolydiscChart K r n i₀).right_inv
        ((disjointPolydiscChart_target K r n i₀).symm ▸ coordBall_antitone K n 0 hk₁ hz₁),
      (disjointPolydiscChart K r n i₀).right_inv
        ((disjointPolydiscChart_target K r n i₀).symm ▸ coordBall_antitone K n 0 hk₂ hz₂)] at h1
  have hshell_diff : ∀ k : ℤ, 0 ≤ k →
      (disjointPolydiscChart K r n i₀).symm '' coordSphere K n 0 k =
        ((disjointPolydiscChart K r n i₀).symm '' coordBall K n 0 k) \
          ((disjointPolydiscChart K r n i₀).symm '' coordBall K n 0 (k + 1)) := by
    intro k hk; ext p; simp only [Set.mem_sdiff, mem_image, mem_coordSphere_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, ⟨hz, hz1⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, fun ⟨w, hw, heq⟩ ↦ hz1 ((hinj_ball (by omega) hk hw hz heq) ▸ hw)⟩
    · rintro ⟨⟨z, hz, rfl⟩, hnot⟩
      exact ⟨z, ⟨hz, fun hz1 ↦ hnot ⟨z, hz1, rfl⟩⟩, rfl⟩
  have hvol_img : ∀ m : ℤ, 0 ≤ m →
      (disjointPolydiscVolumeMeasure K r n).measure.real
        ((disjointPolydiscChart K r n i₀).symm '' coordBall K n 0 m) =
        (Nat.card 𝓀[K] : ℝ) ^ (-0 - (n : ℤ) * m) := fun m hm ↦ by
    have h := measureReal_chart_coordBall_eq K (disjointPolydiscEqualisingAtlas K r n hr) i₀ 0 m
      0 ((disjointPolydiscChart_target K r n i₀).symm ▸ coordBall_antitone K n 0 hm)
      ((hball m hm).measurableSet K) (fun _ _ ↦ by simp)
    rw [disjointPolydiscEqualisingAtlas_chart] at h
    simpa using h
  refine
    { outerDepth := 0
      innerDepth := (d : ℤ)
      outerDepth_le_innerDepth := Int.natCast_nonneg d
      densityExp := 0
      isAtlasBall_largestBall := hU ▸ hball 0 le_rfl
      isAtlasBall_ball := hball (d : ℤ) (Int.natCast_nonneg d)
      mem_ball := ⟨0, self_mem_coordBall K n 0 (d : ℤ), disjointPolydiscChart_symm_zero K r n i₀⟩
      ball_subset_largestBall := hU ▸ image_mono (coordBall_antitone K n 0 (Int.natCast_nonneg d))
      measureReal_ball_eq := hvol_img (d : ℤ) (Int.natCast_nonneg d)
      measureReal_largestBall_eq := hU ▸ hvol_img 0 le_rfl
      shell := fun k ↦ (disjointPolydiscChart K r n i₀).symm '' coordSphere K n 0 k
      measurableSet_shell := fun k hk ↦ by
        rw [Finset.mem_Ico] at hk; rw [hshell_diff k hk.1]
        exact ((hball k hk.1).measurableSet K).diff ((hball (k + 1) (by omega)).measurableSet K)
      pairwiseDisjoint_shell := fun k₁ hk₁ k₂ hk₂ hne ↦ by
        simp only [Finset.coe_Ico, Set.mem_Ico] at hk₁ hk₂
        rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
        rw [mem_coordSphere_iff] at hz₁ hz₂
        have hz_eq := hinj_ball hk₂.1 hk₁.1 hz₂.1 hz₁.1 heq
        subst hz_eq
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hz₁.2 (coordBall_antitone K n 0 (by omega) hz₂.1)
        · exact hz₂.2 (coordBall_antitone K n 0 (by omega) hz₁.1)
      annulus_eq_biUnion := ?_
      measureReal_shell_eq := ?_
      commonBallExists_of_mem_shell := fun k _ y ⟨z, _, hy⟩ ↦ by
        rw [disjointPolydisc_commonBallExists_iff K r n hr, ← hy, disjointPolydiscChart_symm_fst]
      isAtlasBall_pointJoin_of_mem_shell := fun k hk y ⟨z, hz, hy⟩ ↦ by
        rw [Finset.mem_Ico] at hk
        rw [← hy, disjointPolydisc_pointJoin_eq_of_mem_coordSphere K r n hr i₀ hk.1 hz]
        exact hball k hk.1
      measureReal_pointJoin_of_mem_shell := fun k hk y ⟨z, hz, hy⟩ ↦ by
        rw [Finset.mem_Ico] at hk
        rw [← hy, disjointPolydisc_pointJoin_eq_of_mem_coordSphere K r n hr i₀ hk.1 hz]
        exact hvol_img k hk.1 }
  · rw [hU]
    ext p
    simp only [Set.mem_sdiff, mem_image, mem_iUnion, Finset.mem_Ico, exists_prop]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨z, hz0, rfl⟩, hnot⟩
      obtain ⟨k, hk, hzk⟩ := exists_mem_coordSphere_of_mem_sdiff K 0 (Int.natCast_nonneg d)
        hz0 (fun hzd ↦ hnot ⟨z, hzd, rfl⟩)
      exact ⟨k, Finset.mem_Ico.mp hk, z, hzk, rfl⟩
    · rintro ⟨k, ⟨hk0, hkd⟩, z, hz, rfl⟩
      obtain ⟨hzk, hzk1⟩ := (mem_coordSphere_iff K).mp hz
      refine ⟨⟨z, coordBall_antitone K n 0 hk0 hzk, rfl⟩, fun ⟨w, hwd, heq⟩ ↦ ?_⟩
      have hzw := hinj_ball (Int.natCast_nonneg d) hk0 hwd hzk heq
      subst hzw
      exact hzk1 (coordBall_antitone K n 0 (by omega) hwd)
  · intro k hk
    rw [Finset.mem_Ico] at hk
    have : IsFiniteMeasure (disjointPolydiscVolumeMeasure K r n).measure :=
      (disjointPolydiscVolumeMeasure K r n).isFiniteMeasure
    have hsplit : (disjointPolydiscChart K r n i₀).symm '' coordBall K n 0 k =
        ((disjointPolydiscChart K r n i₀).symm '' coordSphere K n 0 k) ∪
          ((disjointPolydiscChart K r n i₀).symm '' coordBall K n 0 (k + 1)) := by
      rw [hshell_diff k hk.1, Set.sdiff_union_self,
        union_eq_left.mpr (image_mono (coordBall_antitone K n 0 (by omega)))]
    have hdisj : Disjoint ((disjointPolydiscChart K r n i₀).symm '' coordSphere K n 0 k)
        ((disjointPolydiscChart K r n i₀).symm '' coordBall K n 0 (k + 1)) :=
      (hshell_diff k hk.1).symm ▸ disjoint_sdiff_self_left
    have hsum := measureReal_union (μ := (disjointPolydiscVolumeMeasure K r n).measure) hdisj
      ((hball (k + 1) (by omega)).measurableSet K)
    rw [← hsplit, hvol_img k hk.1, hvol_img (k + 1) (by omega)] at hsum
    have hq0 : (Nat.card 𝓀[K] : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hpow : (Nat.card 𝓀[K] : ℝ) ^ (-0 - (n : ℤ) * k) =
        (Nat.card 𝓀[K] : ℝ) ^ (-0 - (n : ℤ) * (k + 1)) * (Nat.card 𝓀[K] : ℝ) ^ n := by
      rw [← zpow_natCast, ← zpow_add₀ hq0]; congr 1; ring
    linarith

/-- Concrete instantiation of `IsKozyrevWavelet` on `DisjointPolydisc K r n` ($r \ge 1$) for a
smooth unitary additive character `χ` of arbitrary conductor `c : ℤ`, depth `d : ℕ`, and
nonzero frequency `j ≠ 0`. -/
@[expose]
noncomputable def disjointPolydiscIsKozyrevWavelet (r n : ℕ) (hr : 1 ≤ r)
    {χ : AddChar K ℂ} (c : ℤ) (hc : ∀ y ∈ UnitaryDoubling.valBall K c, χ y = 1)
    (hc_nontriv : ∃ x₀ ∈ UnitaryDoubling.valBall K (c - 1), χ x₀ ≠ 1)
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (i₀ : Fin r) (d : ℕ) {j : Fin n → 𝓀[K]} (hj : j ≠ 0) :
    let _ : ChartedSpace (Fin n → K) (DisjointPolydisc K r n) :=
      disjointPolydiscChartedSpace K r n
    let _ : HasGroupoid (DisjointPolydisc K r n) (analyticGroupoid K n) :=
      disjointPolydisc_hasGroupoid K r n
    IsKozyrevWavelet K (disjointPolydiscEqualisingAtlas K r n hr)
      (disjointPolydiscWavelet K hc (d : ℤ) hϖ i₀ 0 j)
      ((i₀, (0 : Fin n → 𝒪[K])) : DisjointPolydisc K r n)
      ((disjointPolydiscChart K r n i₀).symm '' coordBall K n 0 (d : ℤ)) := by
  let _ : ChartedSpace (Fin n → K) (DisjointPolydisc K r n) :=
    disjointPolydiscChartedSpace K r n
  let _ : HasGroupoid (DisjointPolydisc K r n) (analyticGroupoid K n) :=
    disjointPolydisc_hasGroupoid K r n
  have hsub_tgt : coordBall K n 0 (d : ℤ) ⊆
      ((disjointPolydiscEqualisingAtlas K r n hr).chart i₀).target := by
    rw [disjointPolydiscEqualisingAtlas_chart, disjointPolydiscChart_target]
    exact coordBall_antitone K n 0 (Int.natCast_nonneg d)
  refine
    { χ := χ
      cond := c
      hc := hc
      hc_nontriv := hc_nontriv
      ϖ := ϖ
      hϖ := hϖ
      chartIdx := i₀
      center := 0
      depth := (d : ℤ)
      depth_ge := Int.natCast_nonneg d
      ball_subset_target := hsub_tgt
      freq := j
      freq_ne_zero := hj
      x_eq := (disjointPolydiscChart_symm_zero K r n i₀).symm
      ball_eq := rfl
      eq_wavelet := ?_ }
  ext p
  change disjointPolydiscWaveletFn K r n χ c (d : ℤ) ϖ i₀ 0 j p =
    manifoldKozyrevWaveletFn K (disjointPolydiscEqualisingAtlas K r n hr) χ c (d : ℤ) ϖ i₀ 0 j p
  by_cases hp : p ∈ (disjointPolydiscChart K r n i₀).symm '' coordBall K n 0 (d : ℤ)
  · obtain ⟨w, hw, rfl⟩ := hp
    have hmk : manifoldKozyrevWaveletFn K (disjointPolydiscEqualisingAtlas K r n hr)
        χ c (d : ℤ) ϖ i₀ 0 j ((disjointPolydiscChart K r n i₀).symm w) =
        kozyrevWaveletFn K n χ c (d : ℤ) ϖ 0 j
          ((disjointPolydiscEqualisingAtlas K r n hr).chart i₀
            ((disjointPolydiscChart K r n i₀).symm w)) := by
      classical
      exact ite_eq_left_iff.mpr fun hn ↦ absurd (⟨w, hw, rfl⟩ :
        (disjointPolydiscChart K r n i₀).symm w ∈
          ((disjointPolydiscEqualisingAtlas K r n hr).chart i₀).symm '' coordBall K n 0 (d : ℤ)) hn
    rw [hmk, disjointPolydiscEqualisingAtlas_chart]
    simp only [disjointPolydiscWaveletFn, disjointPolydiscChart_symm_fst, ↓reduceIte]
  · have hm : p ∉ ((disjointPolydiscEqualisingAtlas K r n hr).chart i₀).symm ''
        coordBall K n 0 (d : ℤ) := hp
    have hmk : manifoldKozyrevWaveletFn K (disjointPolydiscEqualisingAtlas K r n hr)
        χ c (d : ℤ) ϖ i₀ 0 j p = 0 := by
      classical
      exact ite_eq_right_iff.mpr fun hp' ↦ absurd hp' hm
    rw [hmk]
    by_cases hpi : p.1 = i₀
    · simp only [disjointPolydiscWaveletFn, hpi, ↓reduceIte]
      refine kozyrevWaveletFn_apply_of_notMem K χ c (d : ℤ) ϖ 0 j fun hmem ↦ hp ?_
      exact ⟨disjointPolydiscChart K r n i₀ p, hmem,
        (disjointPolydiscChart K r n i₀).left_inv
          (by rw [disjointPolydiscChart_source]; exact hpi)⟩
    · simp [disjointPolydiscWaveletFn, hpi]

/-- **Concrete realization of Theorem 4.2 on $r \cdot \mathcal{O}_K^n$:**
On `DisjointPolydisc K r n` ($r \ge 1$), for any integer exponent `s : ℤ` and any Kozyrev wavelet
`disjointPolydiscWavelet` of arbitrary conductor `c : ℤ` and depth `d : ℕ`, the eigenvalue of
$\Delta_0^s$ is congruent to `r` modulo `q - 1`. -/
theorem disjointPolydisc_waveletEigenvalue_modEq (r n : ℕ) (hr : 1 ≤ r)
    {χ : AddChar K ℂ} (c : ℤ) (hc : ∀ y ∈ UnitaryDoubling.valBall K c, χ y = 1)
    (hc_nontriv : ∃ x₀ ∈ UnitaryDoubling.valBall K (c - 1), χ x₀ ≠ 1)
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (i₀ : Fin r) (d : ℕ) {j : Fin n → 𝓀[K]} (hj : j ≠ 0) (s : ℤ) :
    let _ : ChartedSpace (Fin n → K) (DisjointPolydisc K r n) :=
      disjointPolydiscChartedSpace K r n
    let _ : HasGroupoid (DisjointPolydisc K r n) (analyticGroupoid K n) :=
      disjointPolydisc_hasGroupoid K r n
    qRatMod K (isQAdicRat_waveletEigenvalue K (disjointPolydiscEqualisingAtlas K r n hr) s
      (disjointPolydiscIsKozyrevWavelet K r n hr c hc hc_nontriv hϖ i₀ d hj)
      (disjointPolydisc_largestBall_isAtlasBall K r n hr i₀)) =
      (r : ZMod (Nat.card 𝓀[K] - 1)) := by
  let _ : ChartedSpace (Fin n → K) (DisjointPolydisc K r n) :=
    disjointPolydiscChartedSpace K r n
  let _ : HasGroupoid (DisjointPolydisc K r n) (analyticGroupoid K n) :=
    disjointPolydisc_hasGroupoid K r n
  rw [(waveletEigenvalue_modEq_serreInvariant K (disjointPolydiscEqualisingAtlas K r n hr) s
    (disjointPolydiscIsKozyrevWavelet K r n hr c hc hc_nontriv hϖ i₀ d hj)
    (disjointPolydisc_largestBall_isAtlasBall K r n hr i₀)).2]
  exact LocalField.serreInvariant_disjointPolydisc K r n

end DisjointPolydiscWavelets

end Papers.arxiv_2511_20631

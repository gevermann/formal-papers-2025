module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Baguley, Andreas Göbel, Nicolas
   Klodt, George Skretas, John Sylvester, Viktor Zamaraev, "Temporal Exploration of Random
   Spanning Tree Models", arXiv:2508.03361 (v1), https://arxiv.org/abs/2508.03361. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03361.TemporalDFS
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Stable-or-Diffuse Property of Temporal DFS and Escape Estimates

Formalization of Section 3.2 (`cl:D_G-or-D_H`, `cl:many-good`, `lem:stable-diffuse`, `lem:f-s`,
and `cor:F-S-new`) of Baguley, Göbel, Klodt, Skretas, Sylvester, and Zamaraev, *Temporal
Exploration of Random Spanning Tree Models* (`arXiv:2508.03361v1`), proven under standard Lean
axioms.

## Main declarations

- `reachableIn_congr`, `reachableSet_congr`, `reachableFinset`, `inter_goodVertices_eq_filter`:
  prefix congruence and finite reachability / good-vertex API.
- `fairCoin`, `phase1Step`, `phase1State`, `goodRoundCount`: Phase 1 coin-flipping coupling.
- `prob_many_good_rounds`: lower tail bound on good rounds (`cl:many-good`).
- `temporalDFS_stable_or_diffuse_left`, `temporalDFS_stable_or_diffuse`: stable-or-diffuse
  dichotomy for two independent temporal DFS runs (`lem:stable-diffuse`).
- `temporalDFSFrom`, `temporalDFS_hit_or_escape`, `exists_threshold_temporalDFS_hit_or_escape`:
  continuation temporal DFS and hit-or-escape dichotomy (`lem:f-s`).
- `prob_reachableIn_mul_ge`, `expected_dfs_diff_reachable_dfsBall_ge`,
  `exists_threshold_expected_dfs_diff_reachable_dfsBall_ge`: multi-window reachability boosting and
  expected escape size from a far temporal DFS ball (`cor:F-S-new`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_03361

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Papers.arxiv_2508_03361

/-! ### Prefix-suffix splitting, reachability finsets, and measure helpers -/

section MeasureInfrastructure

variable {V : Type*}

private def finPrefix (T : ℕ) (G : TemporalGraph V) : Fin T → SimpleGraph V := fun i ↦ G i.1

private def extFin (T : ℕ) (f : Fin T → SimpleGraph V) : TemporalGraph V :=
  fun s ↦ if h : s < T then f ⟨s, h⟩ else ⊥

private lemma extFin_finPrefix_eq (T : ℕ) (G : TemporalGraph V) {s : ℕ} (hs : s < T) :
    extFin T (finPrefix T G) s = G s := by simp [extFin, finPrefix, hs]

private lemma measurable_finPrefix (T : ℕ) : Measurable (finPrefix (V := V) T) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply i.1

private lemma measureReal_preimage_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : Measurable f) (hmap : μ.map f = ν)
    {S : Set β} (hS : MeasurableSet S) : μ.real (f ⁻¹' S) = ν.real S := by
  rw [measureReal_def, measureReal_def, ← hmap, Measure.map_apply hf hS]

private lemma rstMeasure_map_finPrefix (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (T : ℕ) : (rstMeasure μ).map (finPrefix T) = Measure.pi (fun _ : Fin T ↦ μ) := by
  rw [rstMeasure_def, ← Measure.infinitePi_eq_pi]
  exact Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin T ↦ i.1) Fin.val_injective

private lemma rstMeasure_map_splitAt (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (T : ℕ) :
    (rstMeasure μ).map (fun G ↦ (finPrefix T G, shift G T)) =
      (Measure.pi (fun _ : Fin T ↦ μ)).prod (rstMeasure μ) := by
  let κ : Fin 2 → Type | ⟨0, _⟩ => Fin T | ⟨1, _⟩ => ℕ
  let e : (Σ i : Fin 2, κ i) ≃ ℕ :=
    { toFun := fun | ⟨⟨0, _⟩, j⟩ => j.1 | ⟨⟨1, _⟩, k⟩ => T + k
      invFun := fun n ↦ if h : n < T then ⟨⟨0, by decide⟩, ⟨n, h⟩⟩ else ⟨⟨1, by decide⟩, n - T⟩
      left_inv := fun
        | ⟨⟨0, _⟩, j⟩ => by simp [j.2]
        | ⟨⟨1, _⟩, k⟩ => by simp [show ¬ (T + k < T) by omega]
      right_inv := fun n ↦ by by_cases h : n < T <;> simp [h]; omega }
  let e₁ := (MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ SimpleGraph V) e).symm
  let e₂ := MeasurableEquiv.piCurry (fun (i : Fin 2) (_ : κ i) ↦ SimpleGraph V)
  let e₃ := MeasurableEquiv.piFinTwo (fun i : Fin 2 ↦ κ i → SimpleGraph V)
  have h1 : (rstMeasure μ).map e₁ = Measure.infinitePi (fun _ : Σ i : Fin 2, κ i ↦ μ) := by
    rw [rstMeasure_def]
    exact ((MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq _).mp
      (Measure.infinitePi_map_piCongrLeft (fun _ : ℕ ↦ μ) e)).symm
  have h2 : (Measure.infinitePi (fun _ : Σ i : Fin 2, κ i ↦ μ)).map e₂ =
      Measure.pi (fun i : Fin 2 ↦ Measure.infinitePi (fun _ : κ i ↦ μ)) := by
    rw [Measure.infinitePi_map_piCurry (fun (i : Fin 2) (_ : κ i) ↦ μ), Measure.infinitePi_eq_pi]
  have h3 : (Measure.pi (fun i : Fin 2 ↦ Measure.infinitePi (fun _ : κ i ↦ μ))).map e₃ =
      (Measure.pi fun _ : Fin T ↦ μ).prod (rstMeasure μ) := by
    rw [(measurePreserving_piFinTwo _).map_eq, rstMeasure_def, Measure.infinitePi_eq_pi]
  rw [show (fun G : TemporalGraph V ↦ (finPrefix T G, shift G T)) = e₃ ∘ e₂ ∘ e₁ from rfl,
    ← Measure.map_map e₃.measurable (e₂.measurable.comp e₁.measurable),
    ← Measure.map_map e₂.measurable e₁.measurable, h1, h2, h3]

/-- Chronological reachability within `T` snapshots depends only on snapshots `0, ..., T - 1`. -/
theorem reachableIn_congr {G₁ G₂ : TemporalGraph V} {T : ℕ} (h : ∀ s < T, G₁ s = G₂ s)
    (u v : V) : ReachableIn G₁ T u v ↔ ReachableIn G₂ T u v :=
  ⟨fun ⟨w⟩ ↦ ⟨{ w with adj := fun i ↦ by rw [← h _ (w.times_lt i)]; exact w.adj i }⟩,
   fun ⟨w⟩ ↦ ⟨{ w with adj := fun i ↦ by rw [h _ (w.times_lt i)]; exact w.adj i }⟩⟩

/-- The reachability set within `T` snapshots depends only on snapshots `0, ..., T - 1`. -/
theorem reachableSet_congr {G₁ G₂ : TemporalGraph V} {T : ℕ} (h : ∀ s < T, G₁ s = G₂ s)
    (S : Set V) : reachableSet G₁ T S = reachableSet G₂ T S := by
  ext x; exact exists_congr fun u ↦ and_congr_right fun _ ↦ reachableIn_congr h u x

/-- The finite set of vertices reachable from `S` in `G` within the first `T` snapshots. -/
noncomputable def reachableFinset [Fintype V] (G : TemporalGraph V) (T : ℕ) (S : Finset V) :
    Finset V := by
  classical exact Finset.univ.filter (fun x ↦ x ∈ reachableSet G T (S : Set V))

@[simp] theorem mem_reachableFinset_iff [Fintype V] (G : TemporalGraph V) (T : ℕ) (S : Finset V)
    (x : V) : x ∈ reachableFinset G T S ↔ x ∈ reachableSet G T (S : Set V) := by
  classical simp [reachableFinset]

theorem reachableFinset_congr [Fintype V] {G₁ G₂ : TemporalGraph V} {T : ℕ}
    (h : ∀ s < T, G₁ s = G₂ s) (S : Finset V) :
    reachableFinset G₁ T S = reachableFinset G₂ T S := by
  ext x; simp [reachableSet_congr h]

theorem reachableFinset_eq_toFinset [Fintype V] (G : TemporalGraph V) (T : ℕ) (S : Finset V)
    [Fintype (reachableSet G T (S : Set V))] :
    reachableFinset G T S = (reachableSet G T (S : Set V)).toFinset := by ext x; simp

theorem inter_goodVertices_eq_filter [Fintype V] [LinearOrder V] (μ : Measure (SimpleGraph V))
    (v : V) (D₁ D₂ : Finset V) [DecidablePred (IsGoodVertex μ v D₂)] :
    D₁ ∩ goodVertices μ v D₂ = D₁.filter (IsGoodVertex μ v D₂) := by
  ext u; simp [mem_goodVertices_iff]

private lemma measurableSet_of_prefix_prod [Finite V] {E : Set (TemporalGraph V × TemporalGraph V)}
    (T₁ T₂ : ℕ)
    (hE : ∀ G₁ G₂ H₁ H₂ : TemporalGraph V,
      (∀ s < T₁, G₁ s = G₂ s) → (∀ s < T₂, H₁ s = H₂ s) → ((G₁, H₁) ∈ E ↔ (G₂, H₂) ∈ E)) :
    MeasurableSet E := by
  rw [show E = (Prod.map (finPrefix T₁) (finPrefix T₂)) ⁻¹'
      ((Prod.map (extFin T₁) (extFin T₂)) ⁻¹' E) by
    ext ⟨G, H⟩; simp only [Set.mem_preimage, Prod.map_apply]
    exact hE G _ H _ (fun _ hs ↦ (extFin_finPrefix_eq T₁ G hs).symm)
      (fun _ hs ↦ (extFin_finPrefix_eq T₂ H hs).symm)]
  exact ((measurable_finPrefix T₁).prodMap (measurable_finPrefix T₂)) MeasurableSet.of_discrete

private lemma measurableSet_prod_of_finite_left {α β : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [MeasurableSpace β] {E : Set (α × β)}
    (hfib : ∀ x : α, MeasurableSet (Prod.mk x ⁻¹' E)) : MeasurableSet E := by
  rw [show E = ⋃ x : α, ({x} : Set α) ×ˢ (Prod.mk x ⁻¹' E) by ext ⟨a, b⟩; simp]
  exact MeasurableSet.iUnion fun x ↦ MeasurableSet.of_discrete.prod (hfib x)

private lemma measureReal_prod_ge_of_fiber {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (α × β)} (hE : MeasurableSet E) {A : Set α} (hA : MeasurableSet A) {c : ℝ}
    (hc : 0 ≤ c) (hfib : ∀ x ∈ A, c ≤ ν.real (Prod.mk x ⁻¹' E)) :
    c * μ.real A ≤ (μ.prod ν).real E := by
  have hlint : ENNReal.ofReal c * μ A ≤ (μ.prod ν) E := by
    rw [Measure.prod_apply hE]
    calc ENNReal.ofReal c * μ A = ∫⁻ _ in A, ENNReal.ofReal c ∂μ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in A, ν (Prod.mk x ⁻¹' E) ∂μ := setLIntegral_mono' hA fun x hx ↦
          (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
            (by simpa [measureReal_def] using hfib x hx)
      _ ≤ ∫⁻ x, ν (Prod.mk x ⁻¹' E) ∂μ := setLIntegral_le_lintegral _ _
  have hto := ENNReal.toReal_mono (measure_ne_top _ _) hlint
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ← measureReal_def, ← measureReal_def] at hto

private lemma probReal_le_of_exp_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {f : α → ℝ} (hf : Integrable (fun x ↦ Real.exp (f x)) ν)
    {S : Set α} {a b : ℝ} (hS : ∀ x ∈ S, a ≤ f x)
    (hint : ∫ x, Real.exp (f x) ∂ν ≤ Real.exp b) : ν.real S ≤ Real.exp (b - a) := by
  have h1 := (mul_le_mul_of_nonneg_left (measureReal_mono fun x hx ↦ Real.exp_le_exp.mpr (hS x hx))
    (Real.exp_pos a).le).trans ((mul_meas_ge_le_integral_of_nonneg (μ := ν)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hf (Real.exp a)).trans hint)
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-a)).le
  rwa [← mul_assoc, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
    neg_add_eq_sub] at h2

private lemma exp_tilt_bound :
    (1 + Real.exp (-(1 / 5 : ℝ))) / 2 ≤ Real.exp (-(9 / 100 : ℝ)) := by
  have h1 : (61 / 50 : ℝ) ≤ Real.exp (1 / 5 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (x := (1 / 5 : ℝ)) (by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h; linarith
  have h2 : Real.exp (-(1 / 5 : ℝ)) ≤ 50 / 61 := by
    rw [Real.exp_neg]
    linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 61 / 50) h1,
      show (61 / 50 : ℝ)⁻¹ = 50 / 61 by norm_num]
  linarith [Real.add_one_le_exp (-(9 / 100 : ℝ))]

private lemma exp_neg_le_inv_two_pow (k : ℕ) {x : ℝ} (hx : (k : ℝ) ≤ x) :
    Real.exp (-x) ≤ ((2 : ℝ) ^ k)⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity)
    ((pow_le_pow_left₀ (by norm_num)
      (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)]) k).trans
      (by rw [← Real.exp_nat_mul, mul_one]; exact Real.exp_le_exp.mpr hx))

private lemma card_add_one_le_of_notMem {α : Type*} {s t : Finset α} {x : α}
    (hx : x ∉ s) (hxt : x ∈ t) (hsub : s ⊆ t) : s.card + 1 ≤ t.card := by
  classical
  rw [← Finset.card_insert_of_notMem hx]; exact Finset.card_le_card (Finset.insert_subset hxt hsub)

private lemma one_sub_card_div_two_card_nonneg [Fintype V] (v : V) (M : Finset V) :
    0 ≤ 1 - (M.card : ℝ) / (2 * Fintype.card V) := by
  have hcard : (M.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Finset.card_le_univ M
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨v⟩
  have : (M.card : ℝ) / (2 * Fintype.card V) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

end MeasureInfrastructure

/-! ### Coin-flipping coupling and the stable-or-diffuse lemma -/

section StableOrDiffuse

variable {V : Type*}

/-- Fair coin distribution on `Bool`, assigning probability `1 / 2` to `true` and `false`. -/
noncomputable def fairCoin : Measure Bool := uniformOnFinset (Finset.univ : Finset Bool)

theorem fairCoin_def : fairCoin = uniformOnFinset (Finset.univ : Finset Bool) := by rw [fairCoin]

instance instIsProbabilityMeasureFairCoin : IsProbabilityMeasure fairCoin := by
  rw [fairCoin_def]; exact isProbabilityMeasure_uniformOnFinset Finset.univ_nonempty

private lemma integral_fairCoin (f : Bool → ℝ) : ∫ b, f b ∂fairCoin = (f true + f false) / 2 := by
  rw [integral_fintype Integrable.of_finite]
  have hs : ∀ b : Bool, fairCoin {b} = (2 : ℝ≥0∞)⁻¹ := fun b ↦ by
    rw [fairCoin_def, uniformOnFinset_singleton (Finset.mem_univ b)]; norm_num
  simp only [Fintype.sum_bool, measureReal_def, hs, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  ring

private lemma integral_pi_succ {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (k : ℕ)
    (f : (Fin k → α) → α → ℝ) :
    ∫ ω, f (Fin.init ω) (ω (Fin.last k)) ∂(Measure.pi fun _ : Fin (k + 1) ↦ ν) =
      ∫ ω₀, (∫ x, f ω₀ x ∂ν) ∂(Measure.pi fun _ : Fin k ↦ ν) := by
  have := Fintype.ofFinite α
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ α) (Fin.last k)
  have he : ∀ ω : Fin (k + 1) → α, e ω = (ω (Fin.last k), Fin.init ω) := fun ω ↦
    Prod.ext rfl (funext fun _ ↦ by simp [e, Fin.init])
  rw [show (fun ω ↦ f (Fin.init ω) (ω (Fin.last k))) =
        fun ω ↦ (fun p : α × (Fin k → α) ↦ f p.2 p.1) (e ω) by funext ω; simp [he],
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ν) (Fin.last k)).integral_comp'
      (g := fun p : α × (Fin k → α) ↦ f p.2 p.1),
    integral_prod_symm _ Integrable.of_finite]

private def gIdx {T : ℕ} (c : Fin T → Bool) : List (Fin T) := (List.finRange T).filter (fun r ↦ c r)

private def hIdx {T : ℕ} (c : Fin T → Bool) : List (Fin T) :=
  (List.finRange T).filter (fun r ↦ !c r)

private def coupIdx {T : ℕ} (c : Fin T → Bool) : Fin T ⊕ Fin T → Fin 3 × Fin T
  | Sum.inl i => if hi : i.1 < (gIdx c).length then (0, (gIdx c)[i.1]'hi) else (1, i)
  | Sum.inr j => if hj : j.1 < (hIdx c).length then (0, (hIdx c)[j.1]'hj) else (2, j)

private lemma coupIdx_injective {T : ℕ} (c : Fin T → Bool) : Function.Injective (coupIdx c) := by
  have hndG : (gIdx c).Nodup := (List.nodup_finRange T).filter _
  have hndH : (hIdx c).Nodup := (List.nodup_finRange T).filter _
  have hdisj : ∀ (i j : ℕ) (hi : i < (gIdx c).length) (hj : j < (hIdx c).length),
      (gIdx c)[i]'hi ≠ (hIdx c)[j]'hj := fun i j hi hj h ↦ by
    have h1 := (List.mem_filter.mp (List.getElem_mem hi)).2
    have h2 := (List.mem_filter.mp (List.getElem_mem hj)).2
    rw [← h] at h2; simp [h1] at h2
  rintro (i₁ | j₁) (i₂ | j₂) h <;> dsimp only [coupIdx] at h <;> split_ifs at h with h1 h2 h2
  all_goals try exact absurd (Prod.mk.inj h).1 (by decide)
  · exact congrArg Sum.inl (Fin.ext ((List.Nodup.getElem_inj_iff hndG).mp (Prod.mk.inj h).2))
  · exact congrArg Sum.inl (Prod.mk.inj h).2
  · exact absurd (Prod.mk.inj h).2 (hdisj _ _ h1 h2)
  · exact absurd (Prod.mk.inj h).2.symm (hdisj _ _ h2 h1)
  · exact congrArg Sum.inr (Fin.ext ((List.Nodup.getElem_inj_iff hndH).mp (Prod.mk.inj h).2))
  · exact congrArg Sum.inr (Prod.mk.inj h).2

private def coupledGraphs {T : ℕ} (c : Fin T → Bool) (ω : Fin 3 × Fin T → SimpleGraph V) :
    (Fin T → SimpleGraph V) × (Fin T → SimpleGraph V) :=
  (fun i ↦ ω (coupIdx c (Sum.inl i)), fun j ↦ ω (coupIdx c (Sum.inr j)))

private lemma coupledGraphs_law [Finite V] (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (T : ℕ) :
    ((Measure.pi fun _ : Fin T ↦ fairCoin).prod (Measure.pi fun _ : Fin 3 × Fin T ↦ μ)).map
      (fun p ↦ coupledGraphs p.1 p.2) =
      (Measure.pi fun _ : Fin T ↦ μ).prod (Measure.pi fun _ : Fin T ↦ μ) := by
  have hfixed : ∀ c : Fin T → Bool,
      (Measure.pi fun _ : Fin 3 × Fin T ↦ μ).map (coupledGraphs c) =
        (Measure.pi fun _ : Fin T ↦ μ).prod (Measure.pi fun _ : Fin T ↦ μ) := fun c ↦ by
    have hpull : (Measure.pi fun _ : Fin 3 × Fin T ↦ μ).map (fun ω p ↦ ω (coupIdx c p)) =
        Measure.pi (fun _ : Fin T ⊕ Fin T ↦ μ) := by
      rw [← Measure.infinitePi_eq_pi, ← Measure.infinitePi_eq_pi]
      exact Measure.map_infinitePi_infinitePi_of_inj (coupIdx_injective c)
    rw [show coupledGraphs c =
        (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin T ⊕ Fin T ↦ SimpleGraph V) ∘
          (fun ω p ↦ ω (coupIdx c p)) from rfl,
      ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hpull,
      (measurePreserving_sumPiEquivProdPi fun _ : Fin T ⊕ Fin T ↦ μ).map_eq]
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete hE, Measure.prod_apply (Measurable.of_discrete hE)]
  have hfib : ∀ c, (Measure.pi fun _ : Fin 3 × Fin T ↦ μ)
      (Prod.mk c ⁻¹' ((fun p : (Fin T → Bool) × _ ↦ coupledGraphs p.1 p.2) ⁻¹' E)) =
      ((Measure.pi fun _ : Fin T ↦ μ).prod (Measure.pi fun _ : Fin T ↦ μ)) E := fun c ↦ by
    rw [← hfixed c, Measure.map_apply Measurable.of_discrete hE]; rfl
  simp_rw [hfib]; simp

private lemma roundPair_law [Finite V] (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (T : ℕ) :
    ((Measure.pi fun _ : Fin T ↦ fairCoin).prod (Measure.pi fun _ : Fin 3 × Fin T ↦ μ)).map
      (fun p (r : Fin T) ↦ (p.1 r, p.2 (0, r))) =
      Measure.pi (fun _ : Fin T ↦ fairCoin.prod μ) := by
  have hpool : (Measure.pi fun _ : Fin 3 × Fin T ↦ μ).map (fun ω (r : Fin T) ↦ ω (0, r)) =
      Measure.pi (fun _ : Fin T ↦ μ) := by
    rw [← Measure.infinitePi_eq_pi, ← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj (f := fun r : Fin T ↦ ((0 : Fin 3), r))
      fun _ _ h ↦ (Prod.mk.inj h).2
  have hprod : ((Measure.pi fun _ : Fin T ↦ fairCoin).prod
      (Measure.pi fun _ : Fin 3 × Fin T ↦ μ)).map (Prod.map id (fun ω (r : Fin T) ↦ ω (0, r))) =
      (Measure.pi fun _ : Fin T ↦ fairCoin).prod (Measure.pi fun _ : Fin T ↦ μ) := by
    rw [← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id, hpool]
  rw [← (measurePreserving_arrowProdEquivProdArrow Bool (SimpleGraph V) (Fin T)
      (fun _ ↦ fairCoin) (fun _ ↦ μ)).symm.map_eq, ← hprod,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  rfl

variable [Fintype V] [LinearOrder V]

/-- One round of the Phase 1 coin-flipping coupling: advance `DG` if `x.1` and `DH` otherwise. -/
noncomputable def phase1Step (v : V) (st : Finset V × Finset V) (x : Bool × SimpleGraph V) :
    Finset V × Finset V :=
  if x.1 then (insert (dfsNext v st.1 x.2) st.1, st.2)
  else (st.1, insert (dfsNext v st.2 x.2) st.2)

theorem phase1Step_def (v : V) (st : Finset V × Finset V) (x : Bool × SimpleGraph V) :
    phase1Step v st x =
      if x.1 then (insert (dfsNext v st.1 x.2) st.1, st.2)
      else (st.1, insert (dfsNext v st.2 x.2) st.2) := by rw [phase1Step]

/-- Visited sets `(DG, DH)` produced by `k` rounds of the Phase 1 coin-flipping coupling. -/
noncomputable def phase1State (v : V) :
    (k : ℕ) → (Fin k → Bool × SimpleGraph V) → Finset V × Finset V
  | 0, _ => ({v}, {v})
  | k + 1, ω => phase1Step v (phase1State v k (Fin.init ω)) (ω (Fin.last k))

@[simp] theorem phase1State_zero (v : V) (ω : Fin 0 → Bool × SimpleGraph V) :
    phase1State v 0 ω = ({v}, {v}) := by rw [phase1State]

@[simp] theorem phase1State_succ (v : V) (k : ℕ) (ω : Fin (k + 1) → Bool × SimpleGraph V) :
    phase1State v (k + 1) ω =
      phase1Step v (phase1State v k (Fin.init ω)) (ω (Fin.last k)) := by rw [phase1State]

/-- Number of rounds among the first `k` in which the candidate next vertex for `DH` is good. -/
noncomputable def goodRoundCount (μ : Measure (SimpleGraph V)) (v : V) :
    (k : ℕ) → (Fin k → Bool × SimpleGraph V) → ℕ
  | 0, _ => 0
  | k + 1, ω =>
    let st := phase1State v k (Fin.init ω)
    goodRoundCount μ v k (Fin.init ω) +
      if dfsNext v st.2 (ω (Fin.last k)).2 ∈ goodVertices μ v st.2 then 1 else 0

@[simp] theorem goodRoundCount_zero (μ : Measure (SimpleGraph V)) (v : V)
    (ω : Fin 0 → Bool × SimpleGraph V) : goodRoundCount μ v 0 ω = 0 := by rw [goodRoundCount]

@[simp] theorem goodRoundCount_succ (μ : Measure (SimpleGraph V)) (v : V) (k : ℕ)
    (ω : Fin (k + 1) → Bool × SimpleGraph V) :
    goodRoundCount μ v (k + 1) ω = goodRoundCount μ v k (Fin.init ω) +
      if dfsNext v (phase1State v k (Fin.init ω)).2 (ω (Fin.last k)).2 ∈
          goodVertices μ v (phase1State v k (Fin.init ω)).2 then 1 else 0 := by
  rw [goodRoundCount]

private noncomputable def goodCoinChoice (v : V) (st : Finset V × Finset V) (F : SimpleGraph V) :
    Bool :=
  decide (dfsNext v st.1 F = dfsNext v st.2 F ∨ dfsNext v st.1 F ∈ st.2)

private noncomputable def progressRoundCount (μ : Measure (SimpleGraph V)) (v : V) :
    (k : ℕ) → (Fin k → Bool × SimpleGraph V) → ℕ
  | 0, _ => 0
  | k + 1, ω =>
    let st := phase1State v k (Fin.init ω)
    let x := ω (Fin.last k)
    progressRoundCount μ v k (Fin.init ω) +
      if dfsNext v st.2 x.2 ∈ goodVertices μ v st.2 ∧ x.1 = goodCoinChoice v st x.2 then 1 else 0

private lemma integral_exp_goodRoundCount_le (μ : Measure (SimpleGraph V))
    [IsProbabilityMeasure μ] (v : V) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ∫ ω, Real.exp (-t * (goodRoundCount μ v k ω : ℝ))
      ∂(Measure.pi fun _ : Fin k ↦ fairCoin.prod μ) ≤ ((1 + Real.exp (-t)) / 2) ^ k := by
  classical
  have := Fintype.ofFinite (SimpleGraph V)
  induction k with
  | zero => simp [measureReal_def]
  | succ k ih =>
    let f : (Fin k → Bool × SimpleGraph V) → Bool × SimpleGraph V → ℝ := fun ω₀ x ↦
      Real.exp (-t * (goodRoundCount μ v k ω₀ : ℝ)) *
        Real.exp (-t * (if dfsNext v (phase1State v k ω₀).2 x.2 ∈
          goodVertices μ v (phase1State v k ω₀).2 then (1 : ℝ) else 0))
    rw [show (fun ω ↦ Real.exp (-t * (goodRoundCount μ v (k + 1) ω : ℝ))) =
        fun ω ↦ f (Fin.init ω) (ω (Fin.last k)) by
      funext ω; dsimp only [f]; rw [goodRoundCount_succ, Nat.cast_add, ← Real.exp_add]
      congr 1; split_ifs <;> simp [mul_add], integral_pi_succ (fairCoin.prod μ) k f]
    have hinner : ∀ ω₀, ∫ x, f ω₀ x ∂(fairCoin.prod μ) ≤
        Real.exp (-t * (goodRoundCount μ v k ω₀ : ℝ)) * ((1 + Real.exp (-t)) / 2) := fun ω₀ ↦ by
      dsimp only [f]; rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [integral_prod _ Integrable.of_finite, integral_fairCoin]
      dsimp only; rw [add_self_div_two]
      set D := (phase1State v k ω₀).2
      set A : Set (SimpleGraph V) := {F | IsGoodVertex μ v D (dfsNext v D F)}
      rw [show (fun F : SimpleGraph V ↦
          Real.exp (-t * (if dfsNext v D F ∈ goodVertices μ v D then (1 : ℝ) else 0))) =
          fun F ↦ 1 - (1 - Real.exp (-t)) * A.indicator (1 : SimpleGraph V → ℝ) F by
        ext F; by_cases hA : IsGoodVertex μ v D (dfsNext v D F) <;> simp [A, hA],
        integral_sub (integrable_const 1) (Integrable.const_mul Integrable.of_finite _),
        integral_const, probReal_univ, one_smul, integral_const_mul,
        integral_indicator_one MeasurableSet.of_discrete]
      nlinarith [measureReal_isGoodVertex_dfsNext_ge_half μ v D,
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)]
    exact (integral_mono Integrable.of_finite Integrable.of_finite hinner).trans
      (by rw [integral_mul_const, pow_succ]; exact mul_le_mul_of_nonneg_right ih (by positivity))

/-- **Claim `cl:many-good`**: after `t` rounds of the coin-flipping coupling, at least `2 t / 5`
rounds produce a good next vertex for `DH` with probability at least `1 - exp (-t / 100)`. -/
theorem prob_many_good_rounds (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (v : V) (t : ℕ) :
    1 - Real.exp (-(t : ℝ) / 100) ≤
      (Measure.pi fun _ : Fin t ↦ fairCoin.prod μ).real
        {ω | 2 * (t : ℝ) / 5 ≤ (goodRoundCount μ v t ω : ℝ)} := by
  classical
  have := Fintype.ofFinite (SimpleGraph V)
  let Q := Measure.pi (fun _ : Fin t ↦ fairCoin.prod μ)
  have hlt : Q.real {ω | (goodRoundCount μ v t ω : ℝ) < 2 * (t : ℝ) / 5} ≤
      Real.exp (-(t : ℝ) / 100) := by
    have h := probReal_le_of_exp_integral (ν := Q)
      (S := {ω | (goodRoundCount μ v t ω : ℝ) < 2 * (t : ℝ) / 5})
      (f := fun ω ↦ -(1 / 5 : ℝ) * (goodRoundCount μ v t ω : ℝ)) Integrable.of_finite
      (a := -(1 / 5 : ℝ) * (2 * (t : ℝ) / 5)) (b := -(9 / 100 : ℝ) * t)
      (fun _ hω ↦ by simp only [Set.mem_ofPred_eq] at hω; linarith)
      ((integral_exp_goodRoundCount_le μ v (by norm_num) t).trans
        ((pow_le_pow_left₀ (by positivity) exp_tilt_bound t).trans_eq
          (by rw [← Real.exp_nat_mul]; congr 1; ring)))
    rwa [show -(9 / 100 : ℝ) * t - -(1 / 5 : ℝ) * (2 * (t : ℝ) / 5) = -(t : ℝ) / 100 by ring] at h
  rw [show {ω | 2 * (t : ℝ) / 5 ≤ (goodRoundCount μ v t ω : ℝ)} =
      {ω | (goodRoundCount μ v t ω : ℝ) < 2 * (t : ℝ) / 5}ᶜ by ext ω; simp,
    probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  linarith

private lemma integral_exp_progress_martingale_eq_one (μ : Measure (SimpleGraph V))
    [IsProbabilityMeasure μ] (v : V) (k : ℕ) :
    let α : ℝ := -Real.log ((1 + Real.exp (-(1 / 5 : ℝ))) / 2)
    ∫ ω, Real.exp (-(1 / 5 : ℝ) * (progressRoundCount μ v k ω : ℝ) +
        α * (goodRoundCount μ v k ω : ℝ))
      ∂(Measure.pi fun _ : Fin k ↦ fairCoin.prod μ) = 1 := by
  classical
  have := Fintype.ofFinite (SimpleGraph V)
  intro α
  have hbase_pos : 0 < (1 + Real.exp (-(1 / 5 : ℝ))) / 2 := by positivity
  have hexp_α : Real.exp α = ((1 + Real.exp (-(1 / 5 : ℝ))) / 2)⁻¹ := by
    rw [show α = -Real.log ((1 + Real.exp (-(1 / 5 : ℝ))) / 2) from rfl, Real.exp_neg,
      Real.exp_log hbase_pos]
  induction k with
  | zero => simp [progressRoundCount, measureReal_def]
  | succ k ih =>
    let stepW : (Fin k → Bool × SimpleGraph V) → Bool × SimpleGraph V → ℝ := fun ω₀ x ↦
      Real.exp (-(1 / 5 : ℝ) *
          (if dfsNext v (phase1State v k ω₀).2 x.2 ∈ goodVertices μ v (phase1State v k ω₀).2 ∧
              x.1 = goodCoinChoice v (phase1State v k ω₀) x.2 then (1 : ℝ) else 0) +
        α * (if dfsNext v (phase1State v k ω₀).2 x.2 ∈ goodVertices μ v (phase1State v k ω₀).2
          then (1 : ℝ) else 0))
    let f : (Fin k → Bool × SimpleGraph V) → Bool × SimpleGraph V → ℝ := fun ω₀ x ↦
      Real.exp (-(1 / 5 : ℝ) * (progressRoundCount μ v k ω₀ : ℝ) +
        α * (goodRoundCount μ v k ω₀ : ℝ)) * stepW ω₀ x
    rw [show (fun ω ↦ Real.exp (-(1 / 5 : ℝ) * (progressRoundCount μ v (k + 1) ω : ℝ) +
          α * (goodRoundCount μ v (k + 1) ω : ℝ))) =
        fun ω ↦ f (Fin.init ω) (ω (Fin.last k)) by
      funext ω; dsimp only [f, stepW]
      rw [progressRoundCount, goodRoundCount_succ, Nat.cast_add, Nat.cast_add, ← Real.exp_add]
      congr 1; split_ifs <;> simp <;> ring, integral_pi_succ (fairCoin.prod μ) k f]
    have hinner : ∀ ω₀, ∫ x, f ω₀ x ∂(fairCoin.prod μ) =
        Real.exp (-(1 / 5 : ℝ) * (progressRoundCount μ v k ω₀ : ℝ) +
          α * (goodRoundCount μ v k ω₀ : ℝ)) := fun ω₀ ↦ by
      dsimp only [f]; rw [integral_const_mul]
      suffices ∫ x, stepW ω₀ x ∂(fairCoin.prod μ) = 1 by rw [this, mul_one]
      rw [integral_prod_symm _ Integrable.of_finite]
      have hcoin : ∀ F : SimpleGraph V, ∫ b, stepW ω₀ (b, F) ∂fairCoin = 1 := fun F ↦ by
        rw [integral_fairCoin]; dsimp only [stepW]
        by_cases hA : dfsNext v (phase1State v k ω₀).2 F ∈ goodVertices μ v (phase1State v k ω₀).2
        · cases goodCoinChoice v (phase1State v k ω₀) F
          · simp only [hA, true_and, Bool.true_eq_false, ↓reduceIte, mul_zero, zero_add, mul_one,
              Real.exp_add, hexp_α]; field_simp [hbase_pos.ne']
          · simp only [hA, true_and, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, mul_one,
              Real.exp_add, hexp_α]; field_simp [hbase_pos.ne']; ring
        · simp [hA]
      simp_rw [hcoin]; simp [measureReal_def]
    simp_rw [hinner]; exact ih

private lemma prob_progress_lt_le (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (v : V) (T : ℕ) :
    (Measure.pi fun _ : Fin T ↦ fairCoin.prod μ).real
      {ω | (progressRoundCount μ v T ω : ℝ) < 4 * (T : ℝ) / 25} ≤
      2 * Real.exp (-(T : ℝ) / 500) := by
  classical
  have := Fintype.ofFinite (SimpleGraph V)
  let Q := Measure.pi (fun _ : Fin T ↦ fairCoin.prod μ)
  let α : ℝ := -Real.log ((1 + Real.exp (-(1 / 5 : ℝ))) / 2)
  have hα : (9 / 100 : ℝ) ≤ α := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (1 + Real.exp (-(1 / 5 : ℝ))) / 2)
      exp_tilt_bound
    rw [Real.log_exp] at h; linarith
  have hlow : Q.real {ω | (goodRoundCount μ v T ω : ℝ) < 2 * (T : ℝ) / 5} ≤
      Real.exp (-(T : ℝ) / 100) := by
    have h := prob_many_good_rounds μ v T
    rw [show {ω | 2 * (T : ℝ) / 5 ≤ (goodRoundCount μ v T ω : ℝ)} =
        {ω | (goodRoundCount μ v T ω : ℝ) < 2 * (T : ℝ) / 5}ᶜ by ext ω; simp,
      probReal_compl_eq_one_sub MeasurableSet.of_discrete] at h
    linarith
  have hbad : Q.real {ω | 2 * (T : ℝ) / 5 ≤ (goodRoundCount μ v T ω : ℝ) ∧
        (progressRoundCount μ v T ω : ℝ) < 4 * (T : ℝ) / 25} ≤ Real.exp (-(T : ℝ) / 250) := by
    have h := probReal_le_of_exp_integral (ν := Q)
      (S := {ω | 2 * (T : ℝ) / 5 ≤ (goodRoundCount μ v T ω : ℝ) ∧
        (progressRoundCount μ v T ω : ℝ) < 4 * (T : ℝ) / 25})
      (f := fun ω ↦ -(1 / 5 : ℝ) * (progressRoundCount μ v T ω : ℝ) +
        α * (goodRoundCount μ v T ω : ℝ))
      Integrable.of_finite (a := (T : ℝ) / 250) (b := 0)
      (fun _ ⟨hA, hB⟩ ↦ by nlinarith [show (0 : ℝ) ≤ (T : ℝ) from Nat.cast_nonneg T])
      (by rw [Real.exp_zero]; exact (integral_exp_progress_martingale_eq_one μ v T).le)
    rwa [show (0 : ℝ) - (T : ℝ) / 250 = -(T : ℝ) / 250 by ring] at h
  have h1 := (measureReal_mono (s₁ := {ω | (progressRoundCount μ v T ω : ℝ) < 4 * (T : ℝ) / 25})
      (s₂ := {ω | (goodRoundCount μ v T ω : ℝ) < 2 * (T : ℝ) / 5} ∪
        {ω | 2 * (T : ℝ) / 5 ≤ (goodRoundCount μ v T ω : ℝ) ∧
          (progressRoundCount μ v T ω : ℝ) < 4 * (T : ℝ) / 25}) fun _ hB ↦
      if hA : _ then Or.inl hA else Or.inr ⟨not_lt.mp hA, hB⟩).trans
    ((measureReal_union_le _ _).trans (add_le_add hlow hbad))
  have hTnn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  linarith [Real.exp_le_exp.mpr (show -(T : ℝ) / 100 ≤ -(T : ℝ) / 500 by linarith),
    Real.exp_le_exp.mpr (show -(T : ℝ) / 250 ≤ -(T : ℝ) / 500 by linarith)]

private noncomputable def phase1GoodOrInter (μ : Measure (SimpleGraph V)) (v : V)
    (DG DH : Finset V) : Finset V :=
  (DG ∩ DH) ∪ (DG ∩ goodVertices μ v DH)

private lemma phase1GoodOrInter_mono (μ : Measure (SimpleGraph V)) [IsFiniteMeasure μ] (v : V)
    {DG₁ DG₂ DH₁ DH₂ : Finset V} (hG : DG₁ ⊆ DG₂) (hH : DH₁ ⊆ DH₂) :
    phase1GoodOrInter μ v DG₁ DH₁ ⊆ phase1GoodOrInter μ v DG₂ DH₂ := fun u hu ↦ by
  rcases Finset.mem_union.mp hu with h1 | h2
  · rcases Finset.mem_inter.mp h1 with ⟨huG, huH⟩
    exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hG huG, hH huH⟩)
  · rcases Finset.mem_inter.mp h2 with ⟨huG, huGood⟩
    exact if hmem : u ∈ DH₂ then Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hG huG, hmem⟩)
      else Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hG huG, (mem_goodVertices_iff ..).mpr
        (isGoodVertex_mono μ hH hmem ((mem_goodVertices_iff ..).mp huGood))⟩)

private lemma phase1_deterministic_step (μ : Measure (SimpleGraph V)) [IsFiniteMeasure μ] (v : V)
    {DG DH : Finset V} (hDG : DG ≠ Finset.univ) (hDH : DH ≠ Finset.univ)
    (x : Bool × SimpleGraph V) :
    let st' := phase1Step v (DG, DH) x
    (DG ∩ DH).card + (phase1GoodOrInter μ v DG DH).card +
      (if dfsNext v DH x.2 ∈ goodVertices μ v DH ∧ x.1 = goodCoinChoice v (DG, DH) x.2
        then 1 else 0) ≤
      (st'.1 ∩ st'.2).card + (phase1GoodOrInter μ v st'.1 st'.2).card := by
  rcases x with ⟨b, F⟩; dsimp only
  have hsubG : DG ⊆ (phase1Step v (DG, DH) (b, F)).1 := by
    rw [phase1Step_def]; split_ifs <;> simp [Finset.subset_insert]
  have hsubH : DH ⊆ (phase1Step v (DG, DH) (b, F)).2 := by
    rw [phase1Step_def]; split_ifs <;> simp [Finset.subset_insert]
  have hI_mono := Finset.card_le_card (Finset.inter_subset_inter hsubG hsubH)
  have hΨ_mono := Finset.card_le_card (phase1GoodOrInter_mono μ v hsubG hsubH)
  split_ifs with hcond
  · rcases hcond with ⟨hgoodH, hb⟩
    set uG := dfsNext v DG F; set uH := dfsNext v DH F
    have huG_not : uG ∉ DG := dfsNext_notMem v hDG F
    have huH_not : uH ∉ DH := dfsNext_notMem v hDH F
    by_cases heq : uG = uH
    · have hst : phase1Step v (DG, DH) (b, F) = (insert uG DG, DH) := by
        simp [phase1Step_def, show b = true by simpa [goodCoinChoice, uG, uH, heq] using hb, uG]
      simp only [hst] at hI_mono ⊢
      have hinc := card_add_one_le_of_notMem (s := phase1GoodOrInter μ v DG DH)
        (t := phase1GoodOrInter μ v (insert uG DG) DH)
        (fun h ↦ (Finset.mem_union.mp h).elim
          (fun h1 ↦ huG_not (Finset.mem_inter.mp h1).1)
          (fun h2 ↦ huG_not (Finset.mem_inter.mp h2).1))
        (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, heq ▸ hgoodH⟩))
        (phase1GoodOrInter_mono μ v (Finset.subset_insert _ _) Finset.Subset.rfl)
      omega
    · by_cases huG_mem : uG ∈ DH
      · have hst : phase1Step v (DG, DH) (b, F) = (insert uG DG, DH) := by
          simp [phase1Step_def,
            show b = true by simpa [goodCoinChoice, uG, uH, huG_mem] using hb, uG]
        simp only [hst] at hΨ_mono ⊢
        have hinc := card_add_one_le_of_notMem (t := insert uG DG ∩ DH)
          (fun h ↦ huG_not (Finset.mem_inter.mp h).1)
          (Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, huG_mem⟩)
          (Finset.inter_subset_inter (Finset.subset_insert _ _) Finset.Subset.rfl)
        omega
      · have huH_mem : uH ∈ DG := (dfsNext_mem_or_mem_of_ne heq).resolve_left huG_mem
        have hst : phase1Step v (DG, DH) (b, F) = (DG, insert uH DH) := by
          simp [phase1Step_def,
            show b = false by simpa [goodCoinChoice, uG, uH, heq, huG_mem] using hb, uH]
        simp only [hst] at hΨ_mono ⊢
        have hinc := card_add_one_le_of_notMem (t := DG ∩ insert uH DH)
          (fun h ↦ huH_not (Finset.mem_inter.mp h).2)
          (Finset.mem_inter.mpr ⟨huH_mem, Finset.mem_insert_self _ _⟩)
          (Finset.inter_subset_inter Finset.Subset.rfl (Finset.subset_insert _ _))
        omega
  · omega

private lemma phase1_progress_or_univ (μ : Measure (SimpleGraph V)) [IsFiniteMeasure μ] (v : V)
    (k : ℕ) (ω : Fin k → Bool × SimpleGraph V) :
    (phase1State v k ω).1 = Finset.univ ∨ (phase1State v k ω).2 = Finset.univ ∨
      progressRoundCount μ v k ω ≤
        ((phase1State v k ω).1 ∩ (phase1State v k ω).2).card +
          (phase1GoodOrInter μ v (phase1State v k ω).1 (phase1State v k ω).2).card := by
  induction k with
  | zero => exact Or.inr (Or.inr (by simp [progressRoundCount]))
  | succ k ih =>
    have hih := ih (Fin.init ω)
    rcases hst : phase1State v k (Fin.init ω) with ⟨DG, DH⟩
    rw [hst] at hih; dsimp only at hih
    by_cases hDG : DG = Finset.univ
    · left; rw [phase1State_succ, hst, phase1Step_def]; split_ifs <;> simp [hDG]
    · by_cases hDH : DH = Finset.univ
      · right; left; rw [phase1State_succ, hst, phase1Step_def]; split_ifs <;> simp [hDH]
      · rcases hih with h1 | h2 | h3
        · exact absurd h1 hDG
        · exact absurd h2 hDH
        · right; right
          have hstep := phase1_deterministic_step μ v hDG hDH (ω (Fin.last k))
          dsimp only at hstep
          rw [phase1State_succ, progressRoundCount, hst]; dsimp only; omega

private lemma filter_finRange_take_getElem {T k : ℕ} (hk : k < T) (p : Fin T → Bool)
    (hp : p ⟨k, hk⟩ = true) :
    let j := (((List.finRange T).take k).filter p).length
    ∃ hj : j < ((List.finRange T).filter p).length,
      ((List.finRange T).filter p)[j]'hj = ⟨k, hk⟩ := by
  intro j
  have htake : (List.finRange T).take (k + 1) = (List.finRange T).take k ++ [⟨k, hk⟩] := by
    rw [List.take_succ_eq_append_getElem (by simp [hk])]; simp
  have hfilt : (List.finRange T).filter p =
      (((List.finRange T).take k).filter p ++ [⟨k, hk⟩]) ++
        ((List.finRange T).drop (k + 1)).filter p := by
    conv_lhs => rw [← List.take_append_drop (k + 1) (List.finRange T), htake]
    rw [List.filter_append, List.filter_append]; simp [hp]
  have hj : j < ((List.finRange T).filter p).length := by rw [hfilt]; simp [j]
  refine ⟨hj, ?_⟩
  have h1 : ((List.finRange T).filter p)[j]'hj =
      ((((List.finRange T).take k).filter p ++ [⟨k, hk⟩]) ++
        ((List.finRange T).drop (k + 1)).filter p)[j]'(by rw [← hfilt]; exact hj) := by
    simp_rw [hfilt]
  rw [h1, List.getElem_append_left (by simp [j]), List.getElem_append_right (le_refl j)]; simp [j]

private lemma phase1_state_eq_coupled {T : ℕ} (v : V) (c : Fin T → Bool)
    (ω : Fin 3 × Fin T → SimpleGraph V) :
    let p := coupledGraphs c ω
    phase1State v T (fun r ↦ (c r, ω (0, r))) =
      (temporalDFS (extFin T p.1) v (gIdx c).length,
       temporalDFS (extFin T p.2) v (hIdx c).length) := by
  intro p
  suffices ∀ (k : ℕ) (hk : k ≤ T),
      phase1State v k (fun i : Fin k ↦ (c ⟨i.1, lt_of_lt_of_le i.2 hk⟩,
        ω (0, ⟨i.1, lt_of_lt_of_le i.2 hk⟩))) =
        (temporalDFS (extFin T p.1) v (((List.finRange T).take k).filter c).length,
         temporalDFS (extFin T p.2) v
           (((List.finRange T).take k).filter (fun r ↦ !c r)).length) by
    simpa [List.take_of_length_le (show (List.finRange T).length ≤ T by simp), gIdx, hIdx] using
      this T le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < T := Nat.lt_of_succ_le hk
    let r : Fin T := ⟨k, hk_lt⟩
    have htake : (List.finRange T).take (k + 1) = (List.finRange T).take k ++ [r] := by
      rw [List.take_succ_eq_append_getElem (by simp [hk_lt])]; simp [r]
    rw [phase1State_succ, show Fin.init (fun i : Fin (k + 1) ↦
        (c ⟨i.1, lt_of_lt_of_le i.2 hk⟩, ω (0, ⟨i.1, lt_of_lt_of_le i.2 hk⟩))) =
        fun i : Fin k ↦ (c ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hk_lt)⟩,
          ω (0, ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hk_lt)⟩)) from rfl,
      ih (Nat.le_of_lt hk_lt), phase1Step_def]
    simp only [Fin.val_last]
    cases hcr : c r
    · rcases filter_finRange_take_getElem hk_lt (fun x ↦ !c x) (by simp [r, hcr]) with ⟨hj, hget⟩
      have hjT : (((List.finRange T).take k).filter (fun x ↦ !c x)).length < T :=
        lt_of_lt_of_le hj (by simpa [List.length_finRange] using
          List.length_filter_le (fun x ↦ !c x) (List.finRange T))
      have hp2 : extFin T p.2 (((List.finRange T).take k).filter (fun x ↦ !c x)).length =
          ω (0, r) := by simp [extFin, hjT, p, coupledGraphs, coupIdx, hIdx, hj, hget, r]
      rw [htake, List.filter_append, List.filter_append]; simp [hcr, r, hp2, temporalDFS_succ]
    · rcases filter_finRange_take_getElem hk_lt c hcr with ⟨hi, hget⟩
      have hiT : (((List.finRange T).take k).filter c).length < T :=
        lt_of_lt_of_le hi (by simpa [List.length_finRange] using
          List.length_filter_le c (List.finRange T))
      have hp1 : extFin T p.1 (((List.finRange T).take k).filter c).length = ω (0, r) := by
        simp [extFin, hiT, p, coupledGraphs, coupIdx, gIdx, hi, hget, r]
      rw [htake, List.filter_append, List.filter_append]; simp [hcr, r, hp1, temporalDFS_succ]

/-- Asymmetric form of **Lemma `lem:stable-diffuse`**: with probability at least
`1 - 2 * exp (-T / 500)`, two independent temporal DFS runs either share at least `T / 50`
vertices or the first run contains at least `T / 50` vertices good with respect to the second. -/
theorem temporalDFS_stable_or_diffuse_left (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (v : V) {T : ℕ} (hT : T ≤ Fintype.card V) :
    1 - 2 * Real.exp (-(T : ℝ) / 500) ≤
      ((rstMeasure μ).prod (rstMeasure μ)).real
        {p : TemporalGraph V × TemporalGraph V |
          (T : ℝ) / 50 ≤ ((temporalDFS p.1 v T ∩ temporalDFS p.2 v T).card : ℝ) ∨
          (T : ℝ) / 50 ≤ ((temporalDFS p.1 v T ∩
            goodVertices μ v (temporalDFS p.2 v T)).card : ℝ)} := by
  classical
  let πT : Measure (Fin T → SimpleGraph V) := Measure.pi (fun _ : Fin T ↦ μ)
  let Q := (Measure.pi fun _ : Fin T ↦ fairCoin).prod (Measure.pi fun _ : Fin 3 × Fin T ↦ μ)
  let E_fin : Set ((Fin T → SimpleGraph V) × (Fin T → SimpleGraph V)) :=
    {q | (T : ℝ) / 50 ≤ ((temporalDFS (extFin T q.1) v T ∩ temporalDFS (extFin T q.2) v T).card : ℝ)
      ∨ (T : ℝ) / 50 ≤ ((temporalDFS (extFin T q.1) v T ∩
        goodVertices μ v (temporalDFS (extFin T q.2) v T)).card : ℝ)}
  have hproj : ((rstMeasure μ).prod (rstMeasure μ)).real
      {p : TemporalGraph V × TemporalGraph V |
        (T : ℝ) / 50 ≤ ((temporalDFS p.1 v T ∩ temporalDFS p.2 v T).card : ℝ) ∨
        (T : ℝ) / 50 ≤ ((temporalDFS p.1 v T ∩
          goodVertices μ v (temporalDFS p.2 v T)).card : ℝ)} =
      Q.real {p | coupledGraphs p.1 p.2 ∈ E_fin} := by
    have hmap : ((rstMeasure μ).prod (rstMeasure μ)).map
        (Prod.map (finPrefix T) (finPrefix T)) = πT.prod πT := by
      rw [← Measure.map_prod_map _ _ (measurable_finPrefix T) (measurable_finPrefix T),
        rstMeasure_map_finPrefix]
    rw [show {p : TemporalGraph V × TemporalGraph V |
          (T : ℝ) / 50 ≤ ((temporalDFS p.1 v T ∩ temporalDFS p.2 v T).card : ℝ) ∨
          (T : ℝ) / 50 ≤ ((temporalDFS p.1 v T ∩
            goodVertices μ v (temporalDFS p.2 v T)).card : ℝ)} =
        Prod.map (finPrefix T) (finPrefix T) ⁻¹' E_fin by
      ext ⟨G, H⟩; simp [E_fin, temporalDFS_congr v fun _ hs ↦ extFin_finPrefix_eq T G hs,
        temporalDFS_congr v fun _ hs ↦ extFin_finPrefix_eq T H hs],
      measureReal_preimage_eq ((measurable_finPrefix T).prodMap (measurable_finPrefix T)) hmap
        MeasurableSet.of_discrete,
      ← measureReal_preimage_eq Measurable.of_discrete (coupledGraphs_law μ T)
        MeasurableSet.of_discrete]
    rfl
  rw [hproj]
  have hsub : {p : (Fin T → Bool) × (Fin 3 × Fin T → SimpleGraph V) |
      4 * (T : ℝ) / 25 ≤ (progressRoundCount μ v T (fun r ↦ (p.1 r, p.2 (0, r))) : ℝ)} ⊆
      {p | coupledGraphs p.1 p.2 ∈ E_fin} := by
    rintro ⟨c, ω⟩ hprog; simp only [Set.mem_ofPred_eq] at hprog ⊢
    set q := coupledGraphs c ω
    set DGf := temporalDFS (extFin T q.1) v T; set DHf := temporalDFS (extFin T q.2) v T
    have hst := phase1_state_eq_coupled v c ω
    have hsubG : (phase1State v T (fun r ↦ (c r, ω (0, r)))).1 ⊆ DGf := by
      have hlen : (gIdx c).length ≤ T := by
        simpa [gIdx, List.length_finRange] using
          List.length_filter_le (fun r ↦ c r) (List.finRange T)
      rw [hst]; exact temporalDFS_mono _ v hlen
    have hsubH : (phase1State v T (fun r ↦ (c r, ω (0, r)))).2 ⊆ DHf := by
      have hlen : (hIdx c).length ≤ T := by
        simpa [hIdx, List.length_finRange] using
          List.length_filter_le (fun r ↦ !c r) (List.finRange T)
      rw [hst]; exact temporalDFS_mono _ v hlen
    change (T : ℝ) / 50 ≤ ((DGf ∩ DHf).card : ℝ) ∨
      (T : ℝ) / 50 ≤ ((DGf ∩ goodVertices μ v DHf).card : ℝ)
    have hTnn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
    rcases phase1_progress_or_univ μ v T (fun r ↦ (c r, ω (0, r))) with h1 | h2 | h3
    · left
      have hDGf : DGf = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ hsubG (h1 ▸ by simp)
      have hle : (T : ℝ) ≤ ((DGf ∩ DHf).card : ℝ) := by
        rw [hDGf, Finset.univ_inter, card_temporalDFS_eq_min]
        exact_mod_cast le_min hT (Nat.le_succ T)
      linarith
    · left
      have hDHf : DHf = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ hsubH (h2 ▸ by simp)
      have hle : (T : ℝ) ≤ ((DGf ∩ DHf).card : ℝ) := by
        rw [hDHf, Finset.inter_univ, card_temporalDFS_eq_min]
        exact_mod_cast le_min hT (Nat.le_succ T)
      linarith
    · have hI := Finset.card_le_card (Finset.inter_subset_inter hsubG hsubH)
      have hΨ := Finset.card_le_card (phase1GoodOrInter_mono μ v hsubG hsubH)
      have hsc : (phase1GoodOrInter μ v DGf DHf).card ≤
          (DGf ∩ DHf).card + (DGf ∩ goodVertices μ v DHf).card := Finset.card_union_le _ _
      have hreal : (progressRoundCount μ v T (fun r ↦ (c r, ω (0, r))) : ℝ) ≤
          2 * (((DGf ∩ DHf).card : ℝ) + ((DGf ∩ goodVertices μ v DHf).card : ℝ)) := by
        exact_mod_cast (show progressRoundCount μ v T (fun r ↦ (c r, ω (0, r))) ≤
          2 * ((DGf ∩ DHf).card + (DGf ∩ goodVertices μ v DHf).card) by omega)
      exact if hI : _ then Or.inl hI else Or.inr (by linarith)
  have hgood : 1 - 2 * Real.exp (-(T : ℝ) / 500) ≤
      Q.real {p | 4 * (T : ℝ) / 25 ≤
        (progressRoundCount μ v T (fun r ↦ (p.1 r, p.2 (0, r))) : ℝ)} := by
    rw [show {p : (Fin T → Bool) × (Fin 3 × Fin T → SimpleGraph V) |
          4 * (T : ℝ) / 25 ≤ (progressRoundCount μ v T (fun r ↦ (p.1 r, p.2 (0, r))) : ℝ)} =
        ((fun p : (Fin T → Bool) × (Fin 3 × Fin T → SimpleGraph V) ↦
          fun r : Fin T ↦ (p.1 r, p.2 (0, r))) ⁻¹'
            {ω | (progressRoundCount μ v T ω : ℝ) < 4 * (T : ℝ) / 25})ᶜ by ext p; simp,
      probReal_compl_eq_one_sub MeasurableSet.of_discrete,
      measureReal_preimage_eq Measurable.of_discrete (roundPair_law μ T) MeasurableSet.of_discrete]
    linarith [prob_progress_lt_le μ v T]
  exact hgood.trans (measureReal_mono hsub)

/-- **Lemma `lem:stable-diffuse`**: for two independent temporal graphs `G, H ~ rstMeasure μ`
and `T ≤ |V|`, with probability at least `1 - 4 * exp (-T / 500)`, either
`|D_T^G(v) ∩ D_T^H(v)| ≥ T / 50` or both `D_T^G(v)` contains at least `T / 50`
`(v, D_T^H(v), μ)`-good vertices and `D_T^H(v)` contains at least `T / 50`
`(v, D_T^G(v), μ)`-good vertices. -/
theorem temporalDFS_stable_or_diffuse (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (v : V) {T : ℕ} (hT : T ≤ Fintype.card V) :
    1 - 4 * Real.exp (-(T : ℝ) / 500) ≤
      ((rstMeasure μ).prod (rstMeasure μ)).real
        {p : TemporalGraph V × TemporalGraph V |
          (T : ℝ) / 50 ≤ ((temporalDFS p.1 v T ∩ temporalDFS p.2 v T).card : ℝ) ∨
          ((T : ℝ) / 50 ≤ ((temporalDFS p.1 v T ∩
            goodVertices μ v (temporalDFS p.2 v T)).card : ℝ) ∧
           (T : ℝ) / 50 ≤ ((temporalDFS p.2 v T ∩
            goodVertices μ v (temporalDFS p.1 v T)).card : ℝ))} := by
  let P := (rstMeasure μ).prod (rstMeasure μ)
  let E₁ : Set (TemporalGraph V × TemporalGraph V) :=
    {p | (T : ℝ) / 50 ≤ ((temporalDFS p.1 v T ∩ temporalDFS p.2 v T).card : ℝ) ∨
      (T : ℝ) / 50 ≤ ((temporalDFS p.1 v T ∩ goodVertices μ v (temporalDFS p.2 v T)).card : ℝ)}
  let E₂ : Set (TemporalGraph V × TemporalGraph V) :=
    {p | (T : ℝ) / 50 ≤ ((temporalDFS p.1 v T ∩ temporalDFS p.2 v T).card : ℝ) ∨
      (T : ℝ) / 50 ≤ ((temporalDFS p.2 v T ∩ goodVertices μ v (temporalDFS p.1 v T)).card : ℝ)}
  have hE₁m : MeasurableSet E₁ := measurableSet_of_prefix_prod T T fun _ _ _ _ hG hH ↦ by
    simp [E₁, temporalDFS_congr v hG, temporalDFS_congr v hH]
  have hE₂m : MeasurableSet E₂ := measurableSet_of_prefix_prod T T fun _ _ _ _ hG hH ↦ by
    simp [E₂, temporalDFS_congr v hG, temporalDFS_congr v hH]
  have hE₁ := temporalDFS_stable_or_diffuse_left μ v hT
  have hE₂ : 1 - 2 * Real.exp (-(T : ℝ) / 500) ≤ P.real E₂ := by
    rwa [show E₂ = Prod.swap ⁻¹' E₁ by ext ⟨G, H⟩; simp [E₁, E₂, Finset.inter_comm],
      measureReal_preimage_eq measurable_swap Measure.prod_swap hE₁m]
  have hcompl := probReal_compl_eq_one_sub (μ := P) (hE₁m.inter hE₂m)
  have hc1 := probReal_compl_eq_one_sub (μ := P) hE₁m
  have hc2 := probReal_compl_eq_one_sub (μ := P) hE₂m
  have hu := measureReal_union_le (μ := P) E₁ᶜ E₂ᶜ
  rw [Set.compl_inter] at hcompl
  exact (by linarith : 1 - 4 * Real.exp (-(T : ℝ) / 500) ≤ P.real (E₁ ∩ E₂)).trans
    (measureReal_mono (s₁ := E₁ ∩ E₂) fun _ ⟨h1, h2⟩ ↦ by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact Or.inl h1
      · exact Or.inl h1
      · exact Or.inl h2
      · exact Or.inr ⟨h1, h2⟩)

end StableOrDiffuse

/-! ### Continuation temporal DFS and the hit-or-escape lemma -/

section HitOrEscape

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Temporal DFS started from an arbitrary initial visited set `D` with root `v`. -/
noncomputable def temporalDFSFrom (v : V) (D : Finset V) (G : TemporalGraph V) : ℕ → Finset V
  | 0 => D
  | t + 1 => insert (dfsNext v (temporalDFSFrom v D G t) (G t)) (temporalDFSFrom v D G t)

@[simp] theorem temporalDFSFrom_zero (v : V) (D : Finset V) (G : TemporalGraph V) :
    temporalDFSFrom v D G 0 = D := by rw [temporalDFSFrom]

@[simp] theorem temporalDFSFrom_succ (v : V) (D : Finset V) (G : TemporalGraph V) (t : ℕ) :
    temporalDFSFrom v D G (t + 1) =
      insert (dfsNext v (temporalDFSFrom v D G t) (G t)) (temporalDFSFrom v D G t) := by
  rw [temporalDFSFrom]

theorem temporalDFSFrom_mono (v : V) (D : Finset V) (G : TemporalGraph V) {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) : temporalDFSFrom v D G t₁ ⊆ temporalDFSFrom v D G t₂ := by
  induction ht with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (Finset.subset_insert _ _)

theorem temporalDFSFrom_shift_succ (v : V) (D : Finset V) (G : TemporalGraph V) (t : ℕ) :
    temporalDFSFrom v D G (t + 1) =
      temporalDFSFrom v (insert (dfsNext v D (G 0)) D) (shift G 1) t := by
  induction t with
  | zero => simp
  | succ t ih => rw [temporalDFSFrom_succ, ih, temporalDFSFrom_succ, shift_apply, Nat.add_comm 1]

theorem temporalDFS_add_eq_temporalDFSFrom (G : TemporalGraph V) (v : V) (t₁ t₂ : ℕ) :
    temporalDFS G v (t₁ + t₂) = temporalDFSFrom v (temporalDFS G v t₁) (shift G t₁) t₂ := by
  induction t₂ with
  | zero => simp
  | succ t₂ ih => rw [← Nat.add_assoc, temporalDFS_succ, temporalDFSFrom_succ, ih, shift_apply]

theorem temporalDFSFrom_congr (v : V) (D : Finset V) {G₁ G₂ : TemporalGraph V} {t : ℕ}
    (h : ∀ s < t, G₁ s = G₂ s) : temporalDFSFrom v D G₁ t = temporalDFSFrom v D G₂ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [temporalDFSFrom_succ]
    rw [ih (fun s hs ↦ h s (Nat.lt_succ_of_lt hs)), h t (Nat.lt_succ_self t)]

private lemma prob_disjoint_temporalDFSFrom_le (μ : Measure (SimpleGraph V))
    [IsProbabilityMeasure μ] (v : V) (D₀ M : Finset V)
    (hM : ∀ u ∈ M, IsGoodVertex μ v D₀ u) (j : ℕ) :
    ∀ D : Finset V, D₀ ⊆ D → Disjoint D M →
      (rstMeasure μ).real {H | Disjoint (temporalDFSFrom v D H j) M} ≤
        (1 - (M.card : ℝ) / (2 * Fintype.card V)) ^ j := by
  classical
  have hbase_nn := one_sub_card_div_two_card_nonneg v M
  have hstep_split : (rstMeasure μ).map (fun H ↦ (H 0, shift H 1)) = μ.prod (rstMeasure μ) := by
    have hpi1 : (Measure.pi fun _ : Fin 1 ↦ μ).map (fun f : Fin 1 → SimpleGraph V ↦ f 0) = μ := by
      rw [← Measure.infinitePi_eq_pi]; exact Measure.infinitePi_map_eval (fun _ : Fin 1 ↦ μ) 0
    rw [show (fun H : TemporalGraph V ↦ (H 0, shift H 1)) =
        Prod.map (fun f : Fin 1 → SimpleGraph V ↦ f 0) id ∘ (fun H ↦ (finPrefix 1 H, shift H 1))
        from rfl,
      ← Measure.map_map ((measurable_pi_apply 0).prodMap measurable_id)
        ((measurable_finPrefix 1).prodMk (measurable_shift 1)), rstMeasure_map_splitAt,
      ← Measure.map_prod_map _ _ (measurable_pi_apply 0) measurable_id, hpi1, Measure.map_id]
  induction j with
  | zero => intro _ _ _; simp only [pow_zero]; exact measureReal_le_one
  | succ j ih =>
    intro D hsub hdisj
    let E : Set (SimpleGraph V × TemporalGraph V) :=
      {p | Disjoint (temporalDFSFrom v (insert (dfsNext v D p.1) D) p.2 j) M}
    have hE_meas : MeasurableSet E := measurableSet_prod_of_finite_left fun _ ↦
      measurableSet_of_prefix j fun _ _ h ↦ by simp [E, temporalDFSFrom_congr v _ h]
    rw [show {H | Disjoint (temporalDFSFrom v D H (j + 1)) M} =
        (fun H : TemporalGraph V ↦ (H 0, shift H 1)) ⁻¹' E by
      ext H; simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, temporalDFSFrom_shift_succ],
      measureReal_preimage_eq ((measurable_pi_apply 0).prodMk (measurable_shift 1)) hstep_split
        hE_meas, measureReal_def, Measure.prod_apply hE_meas]
    let c : ℝ≥0∞ := ENNReal.ofReal ((1 - (M.card : ℝ) / (2 * Fintype.card V)) ^ j)
    let A : Set (SimpleGraph V) := {F | dfsNext v D F ∉ M}
    have hfiber : ∀ F, rstMeasure μ (Prod.mk F ⁻¹' E) ≤ A.indicator (fun _ ↦ c) F := fun F ↦ by
      by_cases hF : F ∈ A
      · simp only [Set.indicator_of_mem hF, c]
        have hih := ih (insert (dfsNext v D F) D) (hsub.trans (Finset.subset_insert _ _))
          (Finset.disjoint_insert_left.mpr ⟨hF, hdisj⟩)
        rw [measureReal_def] at hih
        exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (pow_nonneg hbase_nn j)).mpr hih
      · simp only [Set.indicator_of_notMem hF]
        have hempty : Prod.mk F ⁻¹' E = ∅ := by
          ext H; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, E,
            Set.mem_ofPred_eq]
          intro hdis
          have ht := temporalDFSFrom_mono v (insert (dfsNext v D F) D) H (Nat.zero_le j)
          rw [temporalDFSFrom_zero] at ht
          exact Finset.disjoint_left.mp hdis (ht (Finset.mem_insert_self _ _)) (not_not.mp hF)
        rw [hempty, measure_empty]
    have hreal : (∫⁻ F, rstMeasure μ (Prod.mk F ⁻¹' E) ∂μ).toReal ≤
        (1 - (M.card : ℝ) / (2 * Fintype.card V)) ^ j * μ.real A := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ A))
        ((lintegral_mono hfiber).trans (lintegral_indicator_const MeasurableSet.of_discrete c).le)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hbase_nn j),
        ← measureReal_def] at h1
    have hA_le : μ.real A ≤ 1 - (M.card : ℝ) / (2 * Fintype.card V) := by
      rw [show A = {F | dfsNext v D F ∈ M}ᶜ by ext F; simp [A],
        probReal_compl_eq_one_sub MeasurableSet.of_discrete, measureReal_dfsNext_mem]
      have hsum : (M.card : ℝ) / (2 * Fintype.card V) ≤ ∑ u ∈ M, nextVertProb μ v D u :=
        calc (M.card : ℝ) / (2 * Fintype.card V)
            = ∑ _u ∈ M, ((1 : ℝ) / (2 * Fintype.card V)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ u ∈ M, nextVertProb μ v D u := Finset.sum_le_sum fun u hu ↦
              (isGoodVertex_iff ..).mp (isGoodVertex_mono μ hsub
                (Finset.disjoint_right.mp hdisj hu) (hM u hu))
      linarith
    exact hreal.trans
      (by rw [pow_succ]; exact mul_le_mul_of_nonneg_left hA_le (pow_nonneg hbase_nn j))

private lemma hit_fiber_ge_three_fourths (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (v : V) {T : ℕ} (hT_lo : 20 * Real.sqrt (Fintype.card V) ≤ (T : ℝ)) (hT_pos : (0 : ℝ) < T)
    (DG DH S : Finset V) (hWnot : ((DG \ S).card : ℝ) < (T : ℝ) / 100)
    (hE : (T : ℝ) / 50 ≤ ((DG ∩ DH).card : ℝ) ∨
      (T : ℝ) / 50 ≤ ((DG ∩ goodVertices μ v DH).card : ℝ)) :
    (3 / 4 : ℝ) ≤ (rstMeasure μ).real {H | (temporalDFSFrom v DH H T ∩ S).Nonempty} := by
  have hof_inter : (DH ∩ S).Nonempty →
      (3 / 4 : ℝ) ≤ (rstMeasure μ).real {H | (temporalDFSFrom v DH H T ∩ S).Nonempty} := by
    rintro ⟨x, hx⟩
    rw [show {H : TemporalGraph V | (temporalDFSFrom v DH H T ∩ S).Nonempty} = Set.univ by
      ext H; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have ht := temporalDFSFrom_mono v DH H (Nat.zero_le T); rw [temporalDFSFrom_zero] at ht
      exact ⟨x, Finset.mem_inter.mpr ⟨ht (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩⟩,
      probReal_univ]
    norm_num
  rcases hE with hE1 | hE2
  · refine hof_inter (Finset.card_pos.mp ?_)
    have hcard : ((DG ∩ DH).card : ℝ) ≤ ((DG \ S).card : ℝ) + ((DH ∩ S).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card (show DG ∩ DH ⊆ (DG \ S) ∪ (DH ∩ S) from fun x hx ↦ by
        rcases Finset.mem_inter.mp hx with ⟨hxG, hxH⟩
        exact if hxS : x ∈ S then Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxH, hxS⟩)
          else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxG, hxS⟩))).trans
        (Finset.card_union_le _ _)
    exact_mod_cast (by linarith : (0 : ℝ) < ((DH ∩ S).card : ℝ))
  · set M := (DG ∩ S) ∩ goodVertices μ v DH
    by_cases hdisj : Disjoint DH M
    · have hM_card : (T : ℝ) / 100 ≤ (M.card : ℝ) := by
        have hcard : ((DG ∩ goodVertices μ v DH).card : ℝ) ≤
            ((DG \ S).card : ℝ) + (M.card : ℝ) := by
          exact_mod_cast (Finset.card_le_card (show DG ∩ goodVertices μ v DH ⊆ (DG \ S) ∪ M from
            fun x hx ↦ by
              rcases Finset.mem_inter.mp hx with ⟨hxG, hxGood⟩
              exact if hxS : x ∈ S then Finset.mem_union_right _
                  (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hxG, hxS⟩, hxGood⟩)
                else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxG, hxS⟩))).trans
            (Finset.card_union_le _ _)
        linarith
      have hpos_n : (0 : ℝ) < (Fintype.card V : ℝ) := by
        exact_mod_cast Fintype.card_pos_iff.mpr ⟨v⟩
      have hstep1 : 1 - (M.card : ℝ) / (2 * Fintype.card V) ≤
          Real.exp (-(T : ℝ) / (200 * Fintype.card V)) := by
        have hfrac : (T : ℝ) / (200 * Fintype.card V) ≤ (M.card : ℝ) / (2 * Fintype.card V) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have hneg : -(T : ℝ) / (200 * Fintype.card V) = -((T : ℝ) / (200 * Fintype.card V)) :=
          neg_div _ _
        linarith [Real.add_one_le_exp (-(T : ℝ) / (200 * Fintype.card V))]
      have hpow : (1 - (M.card : ℝ) / (2 * Fintype.card V)) ^ T ≤
          Real.exp (-((T : ℝ) ^ 2 / (200 * Fintype.card V))) :=
        (pow_le_pow_left₀ (one_sub_card_div_two_card_nonneg v M) hstep1 T).trans_eq
          (by rw [← Real.exp_nat_mul]; congr 1; ring)
      have hratio : (2 : ℝ) ≤ (T : ℝ) ^ 2 / (200 * Fintype.card V) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [Real.sq_sqrt hpos_n.le, Real.sqrt_nonneg (Fintype.card V)]
      have hexp2 : Real.exp (-((T : ℝ) ^ 2 / (200 * Fintype.card V))) ≤ 1 / 4 := by
        simpa [show ((2 : ℝ) ^ 2)⁻¹ = 1 / 4 by norm_num] using exp_neg_le_inv_two_pow 2 hratio
      have hmiss := (prob_disjoint_temporalDFSFrom_le μ v DH M
        (fun _ hu ↦ (mem_goodVertices_iff ..).mp (Finset.mem_inter.mp hu).2) T DH
        Finset.Subset.rfl hdisj).trans (hpow.trans hexp2)
      have hcompl := probReal_compl_eq_one_sub (μ := rstMeasure μ)
        (measurableSet_of_prefix T fun _ _ h ↦ by simp [temporalDFSFrom_congr v _ h] :
          MeasurableSet {H : TemporalGraph V | Disjoint (temporalDFSFrom v DH H T) M})
      change (rstMeasure μ).real {H | ¬ Disjoint (temporalDFSFrom v DH H T) M} = _ at hcompl
      refine (by linarith : (3 / 4 : ℝ) ≤
        (rstMeasure μ).real {H | ¬ Disjoint (temporalDFSFrom v DH H T) M}).trans
        (measureReal_mono fun _ hnd ↦ ?_)
      rcases Finset.not_disjoint_iff.mp hnd with ⟨x, hx1, hx2⟩
      exact ⟨x, Finset.mem_inter.mpr ⟨hx1, (Finset.mem_inter.mp (Finset.mem_inter.mp hx2).1).2⟩⟩
    · rcases Finset.not_disjoint_iff.mp hdisj with ⟨x, hxH, hxM⟩
      exact hof_inter ⟨x, Finset.mem_inter.mpr
        ⟨hxH, (Finset.mem_inter.mp (Finset.mem_inter.mp hxM).1).2⟩⟩

/-- **Lemma `lem:f-s`**: for `|V| ≥ 10000`, `20 * √|V| ≤ T ≤ |V| / 2`, independent temporal
graphs `G, H ~ rstMeasure μ`, and any set `S G H` depending only on the first `T` snapshots of
`G` and `H`, either `D_{2T}^H(v)` hits `S` with probability at least `1 / 3` or `D_T^G(v) \ S`
has size at least `T / 100` with probability at least `1 / 3`. -/
theorem temporalDFS_hit_or_escape (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (hn : 10000 ≤ Fintype.card V) (v : V) {T : ℕ}
    (hT_lo : 20 * Real.sqrt (Fintype.card V) ≤ (T : ℝ))
    (hT_hi : (T : ℝ) ≤ (Fintype.card V : ℝ) / 2)
    (S : TemporalGraph V → TemporalGraph V → Finset V)
    (hS : ∀ G₁ G₂ H₁ H₂ : TemporalGraph V,
      (∀ t < T, G₁ t = G₂ t ∧ H₁ t = H₂ t) → S G₁ H₁ = S G₂ H₂) :
    (1 / 3 : ℝ) ≤ ((rstMeasure μ).prod (rstMeasure μ)).real
        {p | (temporalDFS p.2 v (2 * T) ∩ S p.1 p.2).Nonempty} ∨
      (1 / 3 : ℝ) ≤ ((rstMeasure μ).prod (rstMeasure μ)).real
        {p | (T : ℝ) / 100 ≤ ((temporalDFS p.1 v T \ S p.1 p.2).card : ℝ)} := by
  classical
  by_cases hW : (1 / 3 : ℝ) ≤ ((rstMeasure μ).prod (rstMeasure μ)).real
      {p | (T : ℝ) / 100 ≤ ((temporalDFS p.1 v T \ S p.1 p.2).card : ℝ)}
  · exact Or.inr hW
  · left; push Not at hW
    let P := (rstMeasure μ).prod (rstMeasure μ)
    let Q : Set (TemporalGraph V × TemporalGraph V) :=
      {p | (temporalDFS p.2 v (2 * T) ∩ S p.1 p.2).Nonempty}
    let W : Set (TemporalGraph V × TemporalGraph V) :=
      {p | (T : ℝ) / 100 ≤ ((temporalDFS p.1 v T \ S p.1 p.2).card : ℝ)}
    let E : Set (TemporalGraph V × TemporalGraph V) :=
      {p | (T : ℝ) / 50 ≤ ((temporalDFS p.1 v T ∩ temporalDFS p.2 v T).card : ℝ) ∨
        (T : ℝ) / 50 ≤ ((temporalDFS p.1 v T ∩ goodVertices μ v (temporalDFS p.2 v T)).card : ℝ)}
    have hT_ge : (2000 : ℝ) ≤ (T : ℝ) := by
      have hsq : (100 : ℝ) ≤ Real.sqrt (Fintype.card V) := by
        rw [show (100 : ℝ) = Real.sqrt (100 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num; exact_mod_cast hn)
      linarith
    have hT_le : T ≤ Fintype.card V := by
      exact_mod_cast (by linarith [show (0 : ℝ) ≤ (Fintype.card V : ℝ) from Nat.cast_nonneg _] :
        (T : ℝ) ≤ (Fintype.card V : ℝ))
    have hE_prob : (5 / 6 : ℝ) ≤ P.real E := by
      have hinv : Real.exp (-(T : ℝ) / 500) ≤ 1 / 16 := by
        rw [neg_div]; simpa [show ((2 : ℝ) ^ 4)⁻¹ = 1 / 16 by norm_num] using
          exp_neg_le_inv_two_pow 4 (by linarith : ((4 : ℕ) : ℝ) ≤ (T : ℝ) / 500)
      linarith [temporalDFS_stable_or_diffuse_left μ v hT_le]
    have hWE : (1 / 2 : ℝ) ≤ P.real (Wᶜ ∩ E) := by
      have hW_m : MeasurableSet W := measurableSet_of_prefix_prod T T fun _ _ _ _ hG hH ↦ by
        simp [W, temporalDFS_congr v hG, hS _ _ _ _ fun t ht ↦ ⟨hG t ht, hH t ht⟩]
      have hE_m : MeasurableSet E := measurableSet_of_prefix_prod T T fun _ _ _ _ hG hH ↦ by
        simp [E, temporalDFS_congr v hG, temporalDFS_congr v hH]
      have hadd : P.real E = P.real (W ∩ E) + P.real (Wᶜ ∩ E) := by
        conv_lhs => rw [show E = (W ∩ E) ∪ (Wᶜ ∩ E) by ext p; by_cases hp : p ∈ W <;> simp [hp]]
        exact measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1 h1.1)
          (hW_m.compl.inter hE_m)
      linarith [measureReal_mono (μ := P) (Set.inter_subset_left (s := W) (t := E))]
    let πT : Measure (Fin T → SimpleGraph V) := Measure.pi (fun _ : Fin T ↦ μ)
    let splitMap : TemporalGraph V × TemporalGraph V →
        ((Fin T → SimpleGraph V) × (Fin T → SimpleGraph V)) × TemporalGraph V :=
      fun p ↦ ((finPrefix T p.1, finPrefix T p.2), shift p.2 T)
    have hsplit_meas : Measurable splitMap :=
      (((measurable_finPrefix T).comp measurable_fst).prodMk
        ((measurable_finPrefix T).comp measurable_snd)).prodMk
        ((measurable_shift T).comp measurable_snd)
    have hsplit_law : P.map splitMap = (πT.prod πT).prod (rstMeasure μ) := by
      rw [show splitMap = MeasurableEquiv.prodAssoc.symm ∘
          Prod.map (finPrefix T) (fun H ↦ (finPrefix T H, shift H T)) from rfl,
        ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
          ((measurable_finPrefix T).prodMap ((measurable_finPrefix T).prodMk (measurable_shift T))),
        ← Measure.map_prod_map _ _ (measurable_finPrefix T)
          ((measurable_finPrefix T).prodMk (measurable_shift T)),
        rstMeasure_map_finPrefix, rstMeasure_map_splitAt,
        (measurePreserving_prodAssoc πT πT (rstMeasure μ)).symm.map_eq]
    let S' (q : (Fin T → SimpleGraph V) × (Fin T → SimpleGraph V)) :=
      S (extFin T q.1) (extFin T q.2)
    let DG' (q : (Fin T → SimpleGraph V) × (Fin T → SimpleGraph V)) :=
      temporalDFS (extFin T q.1) v T
    let DH' (q : (Fin T → SimpleGraph V) × (Fin T → SimpleGraph V)) :=
      temporalDFS (extFin T q.2) v T
    let A' : Set ((Fin T → SimpleGraph V) × (Fin T → SimpleGraph V)) :=
      {q | ((DG' q \ S' q).card : ℝ) < (T : ℝ) / 100 ∧
        ((T : ℝ) / 50 ≤ ((DG' q ∩ DH' q).card : ℝ) ∨
          (T : ℝ) / 50 ≤ ((DG' q ∩ goodVertices μ v (DH' q)).card : ℝ))}
    let Q' : Set (((Fin T → SimpleGraph V) × (Fin T → SimpleGraph V)) × TemporalGraph V) :=
      {z | (temporalDFSFrom v (DH' z.1) z.2 T ∩ S' z.1).Nonempty}
    have hQ'_meas : MeasurableSet Q' := measurableSet_prod_of_finite_left fun _ ↦
      measurableSet_of_prefix T fun _ _ h ↦ by simp [Q', temporalDFSFrom_congr v _ h]
    have hpreQ : splitMap ⁻¹' Q' = Q := by
      ext ⟨G, H⟩
      have hH2 : temporalDFS H v (2 * T) =
          temporalDFSFrom v (temporalDFS H v T) (shift H T) T := by
        rw [show 2 * T = T + T by omega, temporalDFS_add_eq_temporalDFSFrom]
      simp [Q, Q', splitMap, hH2, DH', S',
        temporalDFS_congr v fun _ hs ↦ extFin_finPrefix_eq T H hs,
        hS _ _ _ _ fun _ ht ↦ ⟨extFin_finPrefix_eq T G ht, extFin_finPrefix_eq T H ht⟩]
    have hA'_eq : (πT.prod πT).real A' = P.real (Wᶜ ∩ E) := by
      rw [show Wᶜ ∩ E = splitMap ⁻¹' (A' ×ˢ Set.univ) by
        ext ⟨G, H⟩; simp [A', W, E, splitMap, DG', DH', S',
          temporalDFS_congr v fun _ hs ↦ extFin_finPrefix_eq T G hs,
          temporalDFS_congr v fun _ hs ↦ extFin_finPrefix_eq T H hs,
          hS _ _ _ _ fun _ ht ↦ ⟨extFin_finPrefix_eq T G ht, extFin_finPrefix_eq T H ht⟩],
        measureReal_preimage_eq hsplit_meas hsplit_law
          (MeasurableSet.of_discrete.prod MeasurableSet.univ),
        measureReal_def, measureReal_def, Measure.prod_prod, measure_univ, mul_one]
    have hQ_ge : (3 / 4 : ℝ) * (πT.prod πT).real A' ≤ P.real Q := by
      have h1 := measureReal_prod_ge_of_fiber (μ := πT.prod πT) (ν := rstMeasure μ)
        (A := A') hQ'_meas MeasurableSet.of_discrete (by norm_num : (0 : ℝ) ≤ 3 / 4)
        fun q hq ↦ hit_fiber_ge_three_fourths μ v hT_lo (by linarith)
          (DG' q) (DH' q) (S' q) hq.1 hq.2
      rwa [← measureReal_preimage_eq hsplit_meas hsplit_law hQ'_meas, hpreQ] at h1
    linarith

/-- Existential-threshold formulation of **Lemma `lem:f-s`**. -/
theorem exists_threshold_temporalDFS_hit_or_escape :
    ∃ N₀ : ℕ, ∀ (W : Type*) [Fintype W] [LinearOrder W], N₀ ≤ Fintype.card W →
      ∀ (μ : Measure (SimpleGraph W)) [IsProbabilityMeasure μ] (v : W) {T : ℕ},
        20 * Real.sqrt (Fintype.card W) ≤ (T : ℝ) → (T : ℝ) ≤ (Fintype.card W : ℝ) / 2 →
        ∀ (S : TemporalGraph W → TemporalGraph W → Finset W),
          (∀ G₁ G₂ H₁ H₂ : TemporalGraph W,
            (∀ t < T, G₁ t = G₂ t ∧ H₁ t = H₂ t) → S G₁ H₁ = S G₂ H₂) →
          (1 / 3 : ℝ) ≤ ((rstMeasure μ).prod (rstMeasure μ)).real
              {p | (temporalDFS p.2 v (2 * T) ∩ S p.1 p.2).Nonempty} ∨
            (1 / 3 : ℝ) ≤ ((rstMeasure μ).prod (rstMeasure μ)).real
              {p | (T : ℝ) / 100 ≤ ((temporalDFS p.1 v T \ S p.1 p.2).card : ℝ)} :=
  ⟨10000, fun _ _ _ hn μ _ v _ hlo hhi S hS ↦ temporalDFS_hit_or_escape μ hn v hlo hhi S hS⟩

end HitOrEscape

/-! ### Reachability boosting and expected escape from a far DFS ball -/

section EscapeFromDFSBall

/-- Multi-window reachability boosting: if `y` reaches `w` within `t` snapshots with probability
at least `p ≤ 1`, then across `k` independent windows of length `t`, `y` reaches `w` within
`k * t` snapshots with probability at least `1 - (1 - p) ^ k`. -/
theorem prob_reachableIn_mul_ge {V : Type*} [Finite V] (μ : Measure (SimpleGraph V))
    [IsProbabilityMeasure μ] {t : ℕ} {p : ℝ} (hp1 : p ≤ 1) {y w : V}
    (hclose : IsClose μ t p y w) (k : ℕ) :
    1 - (1 - p) ^ k ≤ (rstMeasure μ).real {G | ReachableIn G (k * t) y w} := by
  have h1p_nn : 0 ≤ 1 - p := by linarith
  have hrm : ∀ m : ℕ, MeasurableSet {G : TemporalGraph V | ReachableIn G m y w} := fun m ↦
    measurableSet_of_prefix m fun _ _ h ↦ reachableIn_congr h y w
  suffices (rstMeasure μ).real {G | ¬ ReachableIn G (k * t) y w} ≤ (1 - p) ^ k by
    have hcompl := probReal_compl_eq_one_sub (μ := rstMeasure μ) (hrm (k * t))
    change (rstMeasure μ).real {G | ¬ ReachableIn G (k * t) y w} = _ at hcompl; linarith
  induction k with
  | zero => simp only [pow_zero]; exact measureReal_le_one
  | succ k ih =>
    have hsub : {G : TemporalGraph V | ¬ ReachableIn G ((k + 1) * t) y w} ⊆
        {G | ¬ ReachableIn G t y w} ∩ {G | ¬ ReachableIn (shift G t) (k * t) y w} := fun G h ↦ by
      rw [show (k + 1) * t = t + k * t by ring] at h
      exact ⟨fun h1 ↦ h (h1.mono (Nat.le_add_right t (k * t))),
        fun h2 ↦ h ((reachableIn_refl G t y).trans_shift h2)⟩
    let A : Set (Fin t → SimpleGraph V) := {f | ¬ ReachableIn (extFin t f) t y w}
    let B : Set (TemporalGraph V) := {H | ReachableIn H (k * t) y w}ᶜ
    have hA_eq : (Measure.pi fun _ : Fin t ↦ μ).real A =
        (rstMeasure μ).real {G | ¬ ReachableIn G t y w} := by
      rw [← measureReal_preimage_eq (measurable_finPrefix t) (rstMeasure_map_finPrefix μ t)
        MeasurableSet.of_discrete]
      congr 1; ext G; simp [A, reachableIn_congr (fun _ hs ↦ extFin_finPrefix_eq t G hs) y w]
    have hprod_eq : (rstMeasure μ).real
        ({G | ¬ ReachableIn G t y w} ∩ {G | ¬ ReachableIn (shift G t) (k * t) y w}) =
        (rstMeasure μ).real {G | ¬ ReachableIn G t y w} *
          (rstMeasure μ).real {H | ¬ ReachableIn H (k * t) y w} := by
      rw [show {G | ¬ ReachableIn G t y w} ∩ {G | ¬ ReachableIn (shift G t) (k * t) y w} =
          (fun G ↦ (finPrefix t G, shift G t)) ⁻¹' (A ×ˢ B) by
        ext G; simp [A, B, reachableIn_congr (fun _ hs ↦ extFin_finPrefix_eq t G hs) y w],
        measureReal_preimage_eq ((measurable_finPrefix t).prodMk (measurable_shift t))
          (rstMeasure_map_splitAt μ t) (MeasurableSet.of_discrete.prod (hrm (k * t)).compl),
        measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def, hA_eq]; rfl
    have hnot1 : (rstMeasure μ).real {G | ¬ ReachableIn G t y w} ≤ 1 - p := by
      have hcompl := probReal_compl_eq_one_sub (μ := rstMeasure μ) (hrm t)
      change (rstMeasure μ).real {G | ¬ ReachableIn G t y w} = _ at hcompl
      linarith [(isClose_iff ..).mp hclose]
    exact ((measureReal_mono hsub).trans hprod_eq.le).trans
      (by rw [pow_succ']; exact mul_le_mul hnot1 ih measureReal_nonneg h1p_nn)

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- **Lemma `cor:F-S-new`**: for `|V| ≥ 10000`, `p ∈ (0, 1 / 9]`, `20 * √|V| ≤ T ≤ |V| / 2`, a
snapshot distribution `μ` supported on connected graphs, and vertices `u, w` that are
`(3 * T + 4 * t, p)`-far, the expected number of vertices discovered by temporal DFS from `u` in
`T` steps outside the `T`-step reachability set of `dfsBall μ t p w` is at least `T / 300`. -/
theorem expected_dfs_diff_reachable_dfsBall_ge (μ : Measure (SimpleGraph V))
    [IsProbabilityMeasure μ] (hconn : μ {F | F.Connected}ᶜ = 0)
    (hn : 10000 ≤ Fintype.card V) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 9)
    {t T : ℕ} (hT_lo : 20 * Real.sqrt (Fintype.card V) ≤ (T : ℝ))
    (hT_hi : (T : ℝ) ≤ (Fintype.card V : ℝ) / 2)
    {u w : V} (hfar : IsFar μ (3 * T + 4 * t) p u w) :
    (T : ℝ) / 300 ≤
      ∫ G, ((temporalDFS G u T \
        reachableFinset G T (dfsBall μ t p w)).card : ℝ) ∂(rstMeasure μ) := by
  classical
  let B : Finset V := dfsBall μ t p w
  let π2T : Measure (Fin (2 * T) → SimpleGraph V) := Measure.pi (fun _ : Fin (2 * T) ↦ μ)
  let πT : Measure (Fin T → SimpleGraph V) := Measure.pi (fun _ : Fin T ↦ μ)
  let split3 : TemporalGraph V →
      ((Fin (2 * T) → SimpleGraph V) × (Fin T → SimpleGraph V)) × TemporalGraph V :=
    fun G ↦ ((finPrefix (2 * T) G, finPrefix T (shift G (2 * T))), shift G (3 * T))
  have hsplit3_meas : Measurable split3 :=
    ((measurable_finPrefix (2 * T)).prodMk
      ((measurable_finPrefix T).comp (measurable_shift (2 * T)))).prodMk (measurable_shift (3 * T))
  have hsplit3_law : (rstMeasure μ).map split3 = (π2T.prod πT).prod (rstMeasure μ) := by
    have hcomp : MeasurableEquiv.prodAssoc.symm ∘
        (Prod.map id (fun H ↦ (finPrefix T H, shift H T))) ∘
        (fun G ↦ (finPrefix (2 * T) G, shift G (2 * T))) = split3 := by
      funext G; simp [split3, shift_shift, show 2 * T + T = 3 * T by omega]; rfl
    rw [← hcomp, ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        ((measurable_id.prodMap ((measurable_finPrefix T).prodMk (measurable_shift T))).comp
          ((measurable_finPrefix (2 * T)).prodMk (measurable_shift (2 * T)))),
      ← Measure.map_map
        (measurable_id.prodMap ((measurable_finPrefix T).prodMk (measurable_shift T)))
        ((measurable_finPrefix (2 * T)).prodMk (measurable_shift (2 * T))),
      rstMeasure_map_splitAt,
      ← Measure.map_prod_map _ _ measurable_id
        ((measurable_finPrefix T).prodMk (measurable_shift T)),
      Measure.map_id, rstMeasure_map_splitAt,
      (measurePreserving_prodAssoc π2T πT (rstMeasure μ)).symm.map_eq]
  let A_fin : (Fin (2 * T) → SimpleGraph V) × (Fin T → SimpleGraph V) → Finset V := fun q ↦
    temporalDFS (extFin (2 * T) q.1) u (2 * T) ∩
      reachableFinset (reversePrefix (extFin T q.2) T) T B
  let E_good : Set ((Fin (2 * T) → SimpleGraph V) × (Fin T → SimpleGraph V)) :=
    {q | (∀ i : Fin (2 * T), (q.1 i).Connected) ∧ (A_fin q).Nonempty}
  have hhit_lt : (π2T.prod πT).real {q | (A_fin q).Nonempty} < 1 / 3 := by
    have hconn_ae : (π2T.prod πT) {q | ¬ ∀ i : Fin (2 * T), (q.1 i).Connected} = 0 := by
      rw [show {q : (Fin (2 * T) → SimpleGraph V) × (Fin T → SimpleGraph V) |
            ¬ ∀ i : Fin (2 * T), (q.1 i).Connected} =
          (⋃ i : Fin (2 * T), (fun f : Fin (2 * T) → SimpleGraph V ↦ f i) ⁻¹'
            {F | F.Connected}ᶜ) ×ˢ Set.univ by ext ⟨_, _⟩; simp,
        Measure.prod_prod, measure_univ, mul_one]
      refine measure_iUnion_null fun i ↦ ?_
      rw [← Measure.map_apply (measurable_pi_apply i) MeasurableSet.of_discrete,
        show π2T = Measure.infinitePi (fun _ : Fin (2 * T) ↦ μ) from
          (Measure.infinitePi_eq_pi _).symm, Measure.infinitePi_map_eval, hconn]
    have hE_eq : (π2T.prod πT).real E_good = (π2T.prod πT).real {q | (A_fin q).Nonempty} := by
      have hnull : (π2T.prod πT) ({q | (A_fin q).Nonempty} \ E_good) = 0 :=
        measure_mono_null (show _ ⊆ {q | ¬ ∀ i : Fin (2 * T), (q.1 i).Connected} from
          fun _ ⟨h1, h2⟩ hc ↦ h2 ⟨hc, h1⟩) hconn_ae
      have hmeq : (π2T.prod πT) E_good = (π2T.prod πT) {q | (A_fin q).Nonempty} :=
        le_antisymm (measure_mono fun _ h ↦ h.2)
          ((measure_mono (show {q | (A_fin q).Nonempty} ⊆
              E_good ∪ ({q | (A_fin q).Nonempty} \ E_good) from
              fun x hx ↦ by by_cases h : x ∈ E_good <;> simp [hx, h])).trans
            ((measure_union_le E_good _).trans (by rw [hnull, add_zero])))
      simp [measureReal_def, hmeq]
    let R_split : Set (((Fin (2 * T) → SimpleGraph V) × (Fin T → SimpleGraph V)) ×
        TemporalGraph V) :=
      {z | ∃ y ∈ B,
        (∃ a ∈ temporalDFS (extFin (2 * T) z.1.1) u (2 * T), ReachableIn (extFin T z.1.2) T a y) ∧
        (∀ i : Fin (2 * T), (z.1.1 i).Connected) ∧ ReachableIn z.2 (4 * t) y w}
    have hR_meas : MeasurableSet R_split := measurableSet_prod_of_finite_left fun _ ↦
      measurableSet_of_prefix (4 * t) fun _ _ h ↦ by
        simp only [Set.mem_preimage, R_split, Set.mem_ofPred_eq]
        exact exists_congr fun y ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
          and_congr_right fun _ ↦ reachableIn_congr h y w
    have hR_sub : split3 ⁻¹' R_split ⊆ {G | ReachableIn G (3 * T + 4 * t) u w} := by
      rintro G ⟨y, _, ⟨a, ha, hay⟩, hGconn, hyw⟩
      have haG : a ∈ temporalDFS G u (2 * T) := by
        rwa [temporalDFS_congr u fun _ hs ↦ extFin_finPrefix_eq (2 * T) G hs] at ha
      have hayG : ReachableIn (shift G (2 * T)) T a y :=
        (reachableIn_congr (fun _ hs ↦ extFin_finPrefix_eq T (shift G (2 * T)) hs) a y).mp hay
      have huy : ReachableIn G (3 * T) u y := by
        rw [show 3 * T = 2 * T + T by omega]
        exact (mem_temporalDFS_reachableIn (fun s hs ↦ hGconn ⟨s, hs⟩) haG).trans_shift hayG
      exact huy.trans_shift hyw
    have h3p_lt : 3 * p < 1 - (1 - p) ^ 4 := by
      have : 1 - (1 - p) ^ 4 - 3 * p = p * (1 - 6 * p + 4 * p ^ 2 - p ^ 3) := by ring
      have : p ^ 3 ≤ p := by nlinarith [sq_nonneg p]
      nlinarith [sq_nonneg p]
    have hfiber_ge : ∀ q ∈ E_good, 3 * p ≤ (rstMeasure μ).real (Prod.mk q ⁻¹' R_split) := by
      rintro q ⟨hqconn, a, ha⟩
      rcases Finset.mem_inter.mp ha with ⟨ha1, ha2⟩
      rw [mem_reachableFinset_iff, mem_reachableSet_iff] at ha2
      rcases ha2 with ⟨y, hyB, hrev⟩
      have hyB' : y ∈ B := Finset.mem_coe.mp hyB
      have hay := (reachableIn_reversePrefix_iff (extFin T q.2) T y a).mp hrev
      exact h3p_lt.le.trans ((prob_reachableIn_mul_ge μ (by linarith)
        (isClose_symm (mem_dfsBall_isClose hconn hyB')) 4).trans
        (measureReal_mono fun _ hH ↦ ⟨y, hyB', ⟨a, ha1, hay⟩, hqconn, hH⟩))
    have hprod_ge : (3 * p) * (π2T.prod πT).real E_good ≤
        (rstMeasure μ).real {G | ReachableIn G (3 * T + 4 * t) u w} := by
      have h1 := measureReal_prod_ge_of_fiber (μ := π2T.prod πT) (ν := rstMeasure μ)
        hR_meas MeasurableSet.of_discrete (by linarith) hfiber_ge
      rw [← measureReal_preimage_eq hsplit3_meas hsplit3_law hR_meas] at h1
      exact h1.trans (measureReal_mono hR_sub)
    rw [hE_eq] at hprod_ge; nlinarith [(isFar_iff ..).mp hfar]
  let S_set : TemporalGraph V → TemporalGraph V → Finset V := fun G' _ ↦ reachableFinset G' T B
  have hcase1_lt : ((rstMeasure μ).prod (rstMeasure μ)).real
      {q | (temporalDFS q.2 u (2 * T) ∩ S_set q.1 q.2).Nonempty} < 1 / 3 := by
    let revFin : (Fin T → SimpleGraph V) → (Fin T → SimpleGraph V) := fun f i ↦ f i.rev
    have hrev_law : πT.map revFin = πT := by
      rw [show πT = Measure.infinitePi (fun _ : Fin T ↦ μ) from (Measure.infinitePi_eq_pi _).symm]
      exact Measure.map_infinitePi_infinitePi_of_inj Fin.rev_injective
    let m1 : TemporalGraph V × TemporalGraph V →
        (Fin (2 * T) → SimpleGraph V) × (Fin T → SimpleGraph V) :=
      fun q ↦ (finPrefix (2 * T) q.2, revFin (finPrefix T q.1))
    have hm1_meas : Measurable m1 :=
      ((measurable_finPrefix (2 * T)).comp measurable_snd).prodMk
        ((Measurable.of_discrete (f := revFin)).comp ((measurable_finPrefix T).comp measurable_fst))
    have hm1_law : ((rstMeasure μ).prod (rstMeasure μ)).map m1 = π2T.prod πT := by
      rw [show m1 = Prod.map id revFin ∘ Prod.map (finPrefix (2 * T)) (finPrefix T) ∘ Prod.swap
          from rfl,
        ← Measure.map_map (measurable_id.prodMap Measurable.of_discrete)
          (((measurable_finPrefix (2 * T)).prodMap (measurable_finPrefix T)).comp measurable_swap),
        ← Measure.map_map ((measurable_finPrefix (2 * T)).prodMap (measurable_finPrefix T))
          measurable_swap, Measure.prod_swap,
        ← Measure.map_prod_map _ _ (measurable_finPrefix (2 * T)) (measurable_finPrefix T),
        rstMeasure_map_finPrefix, rstMeasure_map_finPrefix,
        ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id, hrev_law]
    have hpre1 : m1 ⁻¹' {q | (A_fin q).Nonempty} =
        {q | (temporalDFS q.2 u (2 * T) ∩ S_set q.1 q.2).Nonempty} := by
      ext ⟨G', H'⟩
      have hG' : reachableFinset (reversePrefix (extFin T (revFin (finPrefix T G'))) T) T B =
          reachableFinset G' T B :=
        reachableFinset_congr (fun s hs ↦ by
          have hs' : T - 1 - s < T := by omega
          simp [reversePrefix_apply, reversePrefixEquiv_apply_of_lt hs, extFin, hs', revFin,
            finPrefix, Fin.rev]; congr 1; omega) B
      simp [A_fin, S_set, m1, temporalDFS_congr u fun _ hs ↦ extFin_finPrefix_eq (2 * T) H' hs, hG']
    rwa [← hpre1, measureReal_preimage_eq hm1_meas hm1_law MeasurableSet.of_discrete]
  have hcase2 := (temporalDFS_hit_or_escape μ hn u hT_lo hT_hi S_set
    fun _ _ _ _ h ↦ reachableFinset_congr (fun s hs ↦ (h s hs).1) B).resolve_left
    (not_le.mpr hcase1_lt)
  let f : TemporalGraph V → ℝ := fun G ↦ ((temporalDFS G u T \ reachableFinset G T B).card : ℝ)
  have hmarg : (1 / 3 : ℝ) ≤ (rstMeasure μ).real {G | (T : ℝ) / 100 ≤ f G} := by
    have hset : {q : TemporalGraph V × TemporalGraph V |
        (T : ℝ) / 100 ≤ ((temporalDFS q.1 u T \ S_set q.1 q.2).card : ℝ)} =
        {G | (T : ℝ) / 100 ≤ f G} ×ˢ Set.univ := by ext ⟨_, _⟩; simp [f, S_set]
    rwa [hset, measureReal_def, Measure.prod_prod, measure_univ, mul_one,
      ← measureReal_def] at hcase2
  have hf_int : Integrable f (rstMeasure μ) :=
    Integrable.of_bound (measurable_of_prefix T fun _ _ h ↦ by
      simp [f, temporalDFS_congr u h, reachableFinset_congr h]).aestronglyMeasurable
      (Fintype.card V : ℝ) (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast Finset.card_le_univ _)
  exact (calc (T : ℝ) / 300 = ((T : ℝ) / 100) * (1 / 3) := by ring
    _ ≤ ((T : ℝ) / 100) * (rstMeasure μ).real {G | (T : ℝ) / 100 ≤ f G} :=
        mul_le_mul_of_nonneg_left hmarg (by positivity)).trans
    (mul_meas_ge_le_integral_of_nonneg (μ := rstMeasure μ)
      (ae_of_all _ fun _ ↦ Nat.cast_nonneg _) hf_int ((T : ℝ) / 100))

/-- Existential-threshold formulation of **Lemma `cor:F-S-new`**. -/
theorem exists_threshold_expected_dfs_diff_reachable_dfsBall_ge :
    ∃ N₀ : ℕ, ∀ (W : Type*) [Fintype W] [LinearOrder W], N₀ ≤ Fintype.card W →
      ∀ (μ : Measure (SimpleGraph W)) [IsProbabilityMeasure μ],
        μ {F | F.Connected}ᶜ = 0 →
        ∀ {p : ℝ}, 0 < p → p ≤ 1 / 9 →
        ∀ {t T : ℕ}, 20 * Real.sqrt (Fintype.card W) ≤ (T : ℝ) →
          (T : ℝ) ≤ (Fintype.card W : ℝ) / 2 →
        ∀ {u w : W}, IsFar μ (3 * T + 4 * t) p u w →
        (T : ℝ) / 300 ≤
          ∫ G, ((temporalDFS G u T \
            reachableFinset G T (dfsBall μ t p w)).card : ℝ) ∂(rstMeasure μ) :=
  ⟨10000, fun _ _ _ hn μ _ hconn _ hp0 hp1 _ _ hlo hhi _ _ hfar ↦
    expected_dfs_diff_reachable_dfsBall_ge μ hconn hn hp0 hp1 hlo hhi hfar⟩

end EscapeFromDFSBall

end Papers.arxiv_2508_03361

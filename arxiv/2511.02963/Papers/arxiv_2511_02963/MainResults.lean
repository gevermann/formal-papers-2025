module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walner Mendonça, Meysam Miralaei,
   Guilherme O. Mota, "Graphs with asymmetric Ramsey properties", arXiv:2511.02963v1,
   https://arxiv.org/abs/2511.02963v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_02963/README.md.
-/

public import Papers.arxiv_2511_02963.ConformalPrimal
public import Papers.arxiv_2511_02963.DenseRamsey

/-!
# Asymmetric Ramsey Separation, Nešetřil–Rödl Theorem, and Three-Color Conjectures

Formalization of the main results, sharpness arguments, Ramsey non-equivalence, Nešetřil–Rödl
clique-free Ramsey theorem, and concluding three-color conjectures from the Introduction,
Section 4, and Section 5 of Walner Mendonça, Meysam
Miralaei, and Guilherme O. Mota, *"Graphs with asymmetric Ramsey properties"*,
`arXiv:2511.02963v1` (`https://arxiv.org/abs/2511.02963v1`), under standard Lean axioms:

1. **Asymptotic probability regime bridge**: strict monotonicity `m₂(K_{ℓ - 1}) < m₂(K_ℓ)` for
   `3 ≤ ℓ` and existence of an intermediate probability schedule `p : ℕ → unitInterval`.
2. **General asymmetric Ramsey separation**: for all `3 ≤ ℓ ≤ k`,
   existence of a finite graph `G` with `G ↛ (K_k, K_ℓ)` and `G → (K_s, K_{ℓ - 1})` for every
   `s ≤ R(k, ℓ) - 1`.
3. **Diagonal vs. asymmetric separation**: specialization `ℓ = k` (`3 ≤ k`).
4. **Sharpness and Ramsey non-equivalence**: optimality of `s ≤ R(k) - 1` (any `s ≥ R(k)` forces
   `G → (K_k, K_k)`) and failure of `IsRamseyEquivalent₂.{u} (K_k, K_k) (K_s, K_{k - 1})`.
5. **Nešetřil–Rödl clique-free Ramsey theorem**: for every `2 ≤ k`, existence of
   a `K_k`-free graph `G` satisfying `G → (K_{k - 1}, K_{k - 1})`.
6. **Three-color conjectures and unconditional `ℓ = 2` cases**: `AsymmetricThreeColorRamseyAt`,
   `AsymmetricThreeColorRamseyConjecture`, `ShiftedThreeColorRamseyAt`,
   `ShiftedThreeColorRamseyConjecture`, characterizations at `ℓ = 2`, and proofs at `ℓ = 2`.
7. **Concrete `k = 3`, `s = 5` non-vacuity verification**: `nonvacuity_mainResults_three_five`.

## Main declarations

- `Papers.arxiv_2511_02963.maximalTwoDensity_pred_lt_self`
- `Papers.arxiv_2511_02963.exists_schedule_between_maximalTwoDensity`
- `Papers.arxiv_2511_02963.exists_graph_not_isEdgeRamsey₂_and_forall_le_isEdgeRamsey₂`
- `Papers.arxiv_2511_02963.exists_graph_not_isEdgeRamsey₂_diag_and_isEdgeRamsey₂`
- `Papers.arxiv_2511_02963.isEdgeRamsey₂_diag_of_cliqueRamsey_le_of_isEdgeRamsey₂`
- `Papers.arxiv_2511_02963.not_isRamseyEquivalent₂_diag_asymmetric`
- `Papers.arxiv_2511_02963.nesetril_rodl_clique_free_ramsey`
- `Papers.arxiv_2511_02963.AsymmetricThreeColorRamseyAt`,
  `Papers.arxiv_2511_02963.AsymmetricThreeColorRamseyConjecture`,
  `Papers.arxiv_2511_02963.ShiftedThreeColorRamseyAt`,
  `Papers.arxiv_2511_02963.ShiftedThreeColorRamseyConjecture`
- `Papers.arxiv_2511_02963.isEdgeRamsey₂_complete_two_iff`,
  `Papers.arxiv_2511_02963.isEdgeRamsey_three_complete_two_iff`,
  `Papers.arxiv_2511_02963.nesetril_rodl_threeColor_ramsey_two`,
  `Papers.arxiv_2511_02963.shifted_threeColor_ramsey_two`,
  `Papers.arxiv_2511_02963.nonvacuity_mainResults_three_five`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.02963v1`):
- Introduction (`\label{thm_NR}`, lines 244–281):
  `nesetril_rodl_clique_free_ramsey`, `exists_graph_not_isEdgeRamsey₂_diag_and_isEdgeRamsey₂`,
  `isEdgeRamsey₂_diag_of_cliqueRamsey_le_of_isEdgeRamsey₂`,
  `not_isRamseyEquivalent₂_diag_asymmetric`.
- Section 4 (`\label{sec:proof}`, lines 690–714): `maximalTwoDensity_pred_lt_self`,
  `exists_schedule_between_maximalTwoDensity`,
  `exists_graph_not_isEdgeRamsey₂_diag_and_isEdgeRamsey₂`.
- Section 5 (`\label{sec:conc}`, lines 716–774):
  `exists_graph_not_isEdgeRamsey₂_and_forall_le_isEdgeRamsey₂`,
  `AsymmetricThreeColorRamseyAt`, `AsymmetricThreeColorRamseyConjecture`,
  `ShiftedThreeColorRamseyAt`, `ShiftedThreeColorRamseyConjecture`,
  `nesetril_rodl_threeColor_ramsey_two`, `shifted_threeColor_ramsey_two`.

## Formalization Notes

None (the `ℓ = 3` dense-hypergraph regime invokes `tendsto_denseRamsey_sharp` together with
the `p n * n ^ s → ∞` guarantee verified by `exists_schedule_between_maximalTwoDensity`).
-/

public section

namespace Papers.arxiv_2511_02963

open TauCeti TauCeti.UniformHypergraph SimpleGraph MeasureTheory ProbabilityTheory Finset
open scoped Finset SimpleGraph ProbabilityTheory unitInterval

/-! ### 1. Asymptotic Probability Regime Bridge -/

private lemma half_le_maximalTwoDensity_complete_pred {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    (1 / 2 : ℝ) ≤ (⊤ : SimpleGraph (Fin (ℓ - 1))).maximalTwoDensity := by
  by_cases h3 : ℓ = 3
  · subst h3
    rw [SimpleGraph.maximalTwoDensity_eq_half_of_ncard_edgeSet_eq_one
      (by rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]; decide)]
  · have hℓ1 : 3 ≤ Fintype.card (Fin (ℓ - 1)) := by rw [Fintype.card_fin]; omega
    rw [SimpleGraph.maximalTwoDensity_top hℓ1, Fintype.card_fin]
    have h4 : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 4 ≤ ℓ)
    rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
    linarith

/-- Strict monotonicity of maximal $2$-density for consecutive complete graphs `K_{ℓ - 1}` and
`K_ℓ` when `3 ≤ ℓ`. -/
theorem maximalTwoDensity_pred_lt_self {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    (⊤ : SimpleGraph (Fin (ℓ - 1))).maximalTwoDensity <
      (⊤ : SimpleGraph (Fin ℓ)).maximalTwoDensity := by
  have hℓtop : (⊤ : SimpleGraph (Fin ℓ)).maximalTwoDensity = ((ℓ : ℝ) + 1) / 2 := by
    rw [SimpleGraph.maximalTwoDensity_top (by simpa using hℓ), Fintype.card_fin]
  rw [hℓtop]
  by_cases h3 : ℓ = 3
  · subst h3
    rw [SimpleGraph.maximalTwoDensity_eq_half_of_ncard_edgeSet_eq_one
      (by rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]; decide)]
    norm_num
  · have hℓ1 : 3 ≤ Fintype.card (Fin (ℓ - 1)) := by rw [Fintype.card_fin]; omega
    rw [SimpleGraph.maximalTwoDensity_top hℓ1, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
    linarith

/-- Existence of an intermediate edge-probability schedule `p : ℕ → unitInterval` strictly between
the lower threshold `C * n ^ (2 - s - 1 / m₂(K_{ℓ - 1}))` and upper threshold
`n ^ (2 - s - 1 / m₂(K_ℓ))` while satisfying `p n * n ^ s → ∞`, for all `2 ≤ s`, `3 ≤ ℓ`, and
`C : ℝ`. -/
theorem exists_schedule_between_maximalTwoDensity {s ℓ : ℕ} (hs : 2 ≤ s) (hℓ : 3 ≤ ℓ)
    (C : ℝ) :
    ∃ p : ℕ → unitInterval,
      (∀ᶠ n : ℕ in Filter.atTop,
        C * (n : ℝ) ^ (2 - (s : ℝ) -
          1 / (⊤ : SimpleGraph (Fin (ℓ - 1))).maximalTwoDensity) ≤ (p n : ℝ)) ∧
      Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ s) Filter.atTop Filter.atTop ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (p n : ℝ) /
          (n : ℝ) ^ ((2 : ℝ) - (s : ℝ) - 1 / (⊤ : SimpleGraph (Fin ℓ)).maximalTwoDensity))
        Filter.atTop (nhds 0) := by
  let m₁ : ℝ := (⊤ : SimpleGraph (Fin (ℓ - 1))).maximalTwoDensity
  let m₂ : ℝ := (⊤ : SimpleGraph (Fin ℓ)).maximalTwoDensity
  have hm₁_ge : (1 / 2 : ℝ) ≤ m₁ := half_le_maximalTwoDensity_complete_pred hℓ
  have hm₁_lt : m₁ < m₂ := maximalTwoDensity_pred_lt_self hℓ
  have hm₁_pos : 0 < m₁ := by linarith
  have hm₂_pos : 0 < m₂ := lt_trans hm₁_pos hm₁_lt
  have hinv_lt : 1 / m₂ < 1 / m₁ := one_div_lt_one_div_of_lt hm₁_pos hm₁_lt
  have hinv₁_le : 1 / m₁ ≤ 2 := by rw [div_le_iff₀ hm₁_pos]; linarith
  let α₁ : ℝ := (2 : ℝ) - (s : ℝ) - 1 / m₁
  let α₂ : ℝ := (2 : ℝ) - (s : ℝ) - 1 / m₂
  let α_mid : ℝ := (α₁ + α₂) / 2
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := Nat.ofNat_le_cast.mpr hs
  have hα_neg : α_mid < 0 := by
    have hinv₁_pos : 0 < 1 / m₁ := one_div_pos.mpr hm₁_pos
    have hinv₂_pos : 0 < 1 / m₂ := one_div_pos.mpr hm₂_pos
    dsimp only [α_mid, α₁, α₂]; linarith
  have hα_low : 0 < α_mid - α₁ := by dsimp only [α_mid, α₁, α₂]; linarith
  have hα_high : α_mid - α₂ < 0 := by dsimp only [α_mid, α₁, α₂]; linarith
  have hα_s_pos : 0 < α_mid + (s : ℝ) := by dsimp only [α_mid, α₁, α₂]; linarith
  let p : ℕ → unitInterval := fun n ↦
    ⟨min 1 ((n : ℝ) ^ α_mid),
      le_min zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      min_le_left _ _⟩
  have hlim_mid : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α_mid) Filter.atTop (nhds 0) :=
    ((tendsto_rpow_neg_atTop (neg_pos.mpr hα_neg)).comp tendsto_natCast_atTop_atTop).congr
      fun _ ↦ by dsimp only [Function.comp_apply]; rw [neg_neg]
  have hp_eq : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) = (n : ℝ) ^ α_mid := by
    filter_upwards [hlim_mid.eventually (Iic_mem_nhds zero_lt_one)] with n hn
    exact min_eq_right hn
  refine ⟨p, ?_, ?_, ?_⟩
  · have hgrow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α_mid - α₁)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hα_low).comp tendsto_natCast_atTop_atTop
    filter_upwards [hp_eq, hgrow.eventually_ge_atTop C, Filter.eventually_ge_atTop 1]
      with n hpn hCn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hpow : (n : ℝ) ^ α_mid = (n : ℝ) ^ (α_mid - α₁) * (n : ℝ) ^ α₁ := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    rw [hpn, hpow]
    exact mul_le_mul_of_nonneg_right hCn (Real.rpow_nonneg hn_pos.le _)
  · have hgrow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α_mid + (s : ℝ)))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hα_s_pos).comp tendsto_natCast_atTop_atTop
    refine hgrow.congr' ?_
    filter_upwards [hp_eq, Filter.eventually_ge_atTop 1] with n hpn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [hpn, ← Real.rpow_natCast (n : ℝ) s, ← Real.rpow_add hn_pos]
  · have hdecay : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α_mid - α₂)) Filter.atTop (nhds 0) :=
      ((tendsto_rpow_neg_atTop (neg_pos.mpr hα_high)).comp tendsto_natCast_atTop_atTop).congr
        fun _ ↦ by dsimp only [Function.comp_apply]; rw [neg_neg]
    refine hdecay.congr' ?_
    filter_upwards [hp_eq, Filter.eventually_ge_atTop 1] with n hpn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [hpn, ← Real.rpow_sub hn_pos]

private lemma exists_mem_inter_of_tendsto_one {s : ℕ} {p : ℕ → unitInterval}
    {E₁ E₂ : ∀ n : ℕ, Set (UniformHypergraph s (Fin n))}
    (h₁ : Filter.Tendsto (fun n ↦ (binomialRandom s (Fin n) (p n)).real (E₁ n))
      Filter.atTop (nhds 1))
    (h₂ : Filter.Tendsto (fun n ↦ (binomialRandom s (Fin n) (p n)).real (E₂ n))
      Filter.atTop (nhds 1)) :
    ∃ (n : ℕ) (H : UniformHypergraph s (Fin n)), H ∈ E₁ n ∧ H ∈ E₂ n := by
  have hhalf : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨n, hn₁, hn₂⟩ :=
    ((h₁.eventually (Ioi_mem_nhds hhalf)).and (h₂.eventually (Ioi_mem_nhds hhalf))).exists
  by_contra! hno
  have hdisj : Disjoint (E₁ n) (E₂ n) := Set.disjoint_iff.mpr fun H ⟨hH₁, hH₂⟩ ↦ hno n H hH₁ hH₂
  let μ := binomialRandom s (Fin n) (p n)
  have hunion : μ.real (E₁ n ∪ E₂ n) = μ.real (E₁ n) + μ.real (E₂ n) :=
    measureReal_union hdisj MeasurableSet.of_discrete
  have hle : μ.real (E₁ n ∪ E₂ n) ≤ 1 := measureReal_le_one
  linarith

/-! ### 2. General Asymmetric Ramsey Separation -/

/-- For all integers `3 ≤ ℓ ≤ k`, there exists a finite simple graph `G` such that
`G ↛ (K_k, K_ℓ)` while `G → (K_s, K_{ℓ - 1})` for every `s ≤ cliqueRamsey k ℓ - 1`. -/
theorem exists_graph_not_isEdgeRamsey₂_and_forall_le_isEdgeRamsey₂ {k ℓ : ℕ}
    (hℓ : 3 ≤ ℓ) (hℓk : ℓ ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      ¬ G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin k)) (⊤ : SimpleGraph (Fin ℓ)) ∧
      ∀ s ≤ SimpleGraph.cliqueRamsey k ℓ - 1,
        G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin (ℓ - 1))) := by
  let s₀ : ℕ := SimpleGraph.cliqueRamsey k ℓ - 1
  have hRge : 6 ≤ SimpleGraph.cliqueRamsey k ℓ := by
    simpa [SimpleGraph.cliqueRamsey_three_three] using
      SimpleGraph.cliqueRamsey_mono (by omega : 3 ≤ k) hℓ
  have hs₀_ge : 2 ≤ s₀ := by omega
  have hs₀_lt : s₀ < SimpleGraph.cliqueRamsey k ℓ := by omega
  obtain ⟨η, hη, C, _, hdense⟩ := tendsto_denseRamsey_sharp hs₀_ge hℓ
  obtain ⟨p, hp_thresh, hp_low, hp_high⟩ :=
    exists_schedule_between_maximalTwoDensity hs₀_ge hℓ C
  have hP₁ := hdense p hp_thresh hp_low
  have hP₂ := tendsto_binomialRandom_exists_linear_isCliqueConformal_of_two_le
    hs₀_ge hℓ hp_low hp_high hη
  obtain ⟨n, H, hH₁, H₀, hsub, hlin, hconf, hcard⟩ := exists_mem_inter_of_tendsto_one hP₁ hP₂
  refine ⟨n, H₀.toHypergraph.primalGraph,
    not_isEdgeRamsey₂_primalGraph_of_isLinear_of_isCliqueConformal hℓ hℓk hs₀_lt hlin hconf,
    fun s hs ↦ ?_⟩
  exact (hH₁ H₀ hsub hcard).mono_target
    (SimpleGraph.isContained_top_iff.mpr ⟨Fin.castLEEmb hs⟩) (IsContained.refl _)

/-! ### 3. Diagonal vs. Asymmetric Separation -/

/-- For every integer `3 ≤ k`, there exists a finite simple graph `G` such that `G ↛ (K_k, K_k)`
while `G → (K_{cliqueRamsey k k - 1}, K_{k - 1})`. -/
theorem exists_graph_not_isEdgeRamsey₂_diag_and_isEdgeRamsey₂ {k : ℕ} (hk : 3 ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      ¬ G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin k)) (⊤ : SimpleGraph (Fin k)) ∧
      G.IsEdgeRamsey₂
        (⊤ : SimpleGraph (Fin (SimpleGraph.cliqueRamsey k k - 1)))
        (⊤ : SimpleGraph (Fin (k - 1))) := by
  obtain ⟨n, G, hnot, hforall⟩ :=
    exists_graph_not_isEdgeRamsey₂_and_forall_le_isEdgeRamsey₂ hk le_rfl
  exact ⟨n, G, hnot, hforall _ le_rfl⟩

/-! ### 4. Sharpness at `s ≥ R(k)` and Ramsey Non-Equivalence -/

/-- Optimality of `s ≤ cliqueRamsey k k - 1`: for any `3 ≤ k` and `cliqueRamsey k k ≤ s`, every
graph `G` satisfying `G → (K_s, K_{k - 1})` also satisfies `G → (K_k, K_k)`. -/
theorem isEdgeRamsey₂_diag_of_cliqueRamsey_le_of_isEdgeRamsey₂ {k s : ℕ} (hk : 3 ≤ k)
    (hs : SimpleGraph.cliqueRamsey k k ≤ s) {V : Type*} {G : SimpleGraph V}
    (hR : G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin (k - 1)))) :
    G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin k)) (⊤ : SimpleGraph (Fin k)) := by
  let C₀ : G.EdgeLabeling (Fin 2) := fun _ ↦ 0
  have hno1 : ¬ ((⊤ : SimpleGraph (Fin (k - 1))) ⊑ C₀.labelGraph 1) := by
    rintro ⟨f⟩
    have hadj := f.toHom.map_adj
      (by simp [Fin.ext_iff] : (⊤ : SimpleGraph (Fin (k - 1))).Adj ⟨0, by omega⟩ ⟨1, by omega⟩)
    obtain ⟨_, hcol⟩ := (EdgeLabeling.labelGraph_adj _ _).mp hadj
    exact Fin.zero_ne_one hcol
  have hKs : (⊤ : SimpleGraph (Fin s)) ⊑ C₀.labelGraph 0 :=
    (SimpleGraph.isEdgeRamsey₂_iff.mp hR C₀).resolve_right hno1
  have hKR : (⊤ : SimpleGraph (Fin (SimpleGraph.cliqueRamsey k k))) ⊑ G :=
    (SimpleGraph.isContained_top_iff.mpr ⟨Fin.castLEEmb hs⟩).trans
      (hKs.trans (SimpleGraph.IsContained.of_le (EdgeLabeling.labelGraph_le C₀)))
  exact hKR.isEdgeRamsey₂ (SimpleGraph.isEdgeRamsey₂_top_cliqueRamsey k k)

/-- Non-equivalence in universe `u`: for every `3 ≤ k` and every `s ≤ cliqueRamsey k k - 1`, the
diagonal pair `(K_k, K_k)` and the asymmetric pair `(K_s, K_{k - 1})` are not
Ramsey-equivalent. -/
theorem not_isRamseyEquivalent₂_diag_asymmetric.{u} {k s : ℕ} (hk : 3 ≤ k)
    (hs : s ≤ SimpleGraph.cliqueRamsey k k - 1) :
    ¬ IsRamseyEquivalent₂.{u}
      (⊤ : SimpleGraph (Fin k)) (⊤ : SimpleGraph (Fin k))
      (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin (k - 1))) := by
  obtain ⟨n, G, hnot, hforall⟩ :=
    exists_graph_not_isEdgeRamsey₂_and_forall_le_isEdgeRamsey₂ hk le_rfl
  have hyes := hforall s hs
  let G' : SimpleGraph (ULift.{u} (Fin n)) := G.comap ULift.down
  let e : G' ≃g G := { toEquiv := Equiv.ulift, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  intro heq
  have hiff := (isRamseyEquivalent₂_iff.mp heq) (ULift.{u} (Fin n)) G'
  exact hnot ((e.isEdgeRamsey₂_iff.mp)
    (hiff.mpr ((e.isEdgeRamsey₂_iff.mpr) hyes)))

/-! ### 5. Nešetřil–Rödl Clique-Free Ramsey Theorem -/

/-- **Nešetřil–Rödl clique-free Ramsey theorem**: for every integer `2 ≤ k`, there exists a
`K_k`-free finite graph `G` satisfying `G → (K_{k - 1}, K_{k - 1})`. -/
theorem nesetril_rodl_clique_free_ramsey {k : ℕ} (hk : 2 ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      ¬ ((⊤ : SimpleGraph (Fin k)) ⊑ G) ∧
      G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin (k - 1))) (⊤ : SimpleGraph (Fin (k - 1))) := by
  by_cases hk2 : k = 2
  · subst hk2
    refine ⟨1, (⊥ : SimpleGraph (Fin 1)), ?_, ?_⟩
    · rintro ⟨f⟩
      have hcard := Fintype.card_le_of_injective f f.injective
      simp only [Fintype.card_fin] at hcard
      omega
    · rw [SimpleGraph.isEdgeRamsey₂_iff]
      intro _
      exact Or.inl ⟨⟨⟨fun _ ↦ 0, fun {a b} hab ↦ (hab (Fin.ext (by omega))).elim⟩,
        fun _ _ _ ↦ Fin.ext (by omega)⟩⟩
  · by_cases hk3 : k = 3
    · subst hk3
      refine ⟨2, (⊤ : SimpleGraph (Fin 2)), ?_, ?_⟩
      · rintro ⟨f⟩
        have hcard := Fintype.card_le_of_injective f f.injective
        simp only [Fintype.card_fin] at hcard
        omega
      · rw [SimpleGraph.isEdgeRamsey₂_iff]
        intro C
        have h01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
        have hcopy : ∀ {c₀ : Fin 2}, C.get 0 1 h01 = c₀ →
            (⊤ : SimpleGraph (Fin 2)) ⊑ C.labelGraph c₀ := fun {c₀} hc₀ ↦ by
          refine ⟨⟨⟨id, fun {i j} hij ↦ ?_⟩, Function.injective_id⟩⟩
          rw [EdgeLabeling.labelGraph_adj]
          fin_cases i <;> fin_cases j
          · exact (hij rfl).elim
          · exact ⟨h01, hc₀⟩
          · refine ⟨h01.symm, ?_⟩
            change C.get 1 0 h01.symm = c₀
            rw [EdgeLabeling.get_comm, hc₀]
          · exact (hij rfl).elim
        by_cases hc : C.get 0 1 h01 = 0
        · exact Or.inl (hcopy hc)
        · have hc1 : C.get 0 1 h01 = 1 := by
            have hlt : (C.get 0 1 h01).1 < 2 := Fin.is_lt (C.get 0 1 h01)
            have hne0 : (C.get 0 1 h01).1 ≠ 0 := fun h ↦ hc (Fin.ext h)
            exact Fin.ext (by omega)
          exact Or.inr (hcopy hc1)
    · have hk4 : 4 ≤ k := by omega
      have hs : 2 ≤ k - 1 := by omega
      have hk3' : 3 ≤ k := by omega
      obtain ⟨η, hη, C, _, hdense⟩ := tendsto_denseRamsey hs hk4
      obtain ⟨p, hp_thresh, hp_low, hp_high⟩ :=
        exists_schedule_between_maximalTwoDensity hs hk3' C
      have hP₁ := hdense p hp_thresh
      have hP₂ := tendsto_binomialRandom_exists_linear_isCliqueConformal_of_two_le
        hs hk3' hp_low hp_high hη
      obtain ⟨n, H, hH₁, H₀, hsub, _, hconf, hcard⟩ := exists_mem_inter_of_tendsto_one hP₁ hP₂
      exact ⟨n, H₀.toHypergraph.primalGraph,
        not_isContained_completeGraph_of_isCliqueConformal_of_lt hconf (by omega),
        hH₁ H₀ hsub hcard⟩

/-! ### 6. Three-Color Conjectures and Unconditional `ℓ = 2` Proofs -/

/-- Instance predicate at `(k, ℓ)` for the three-color asymmetric Ramsey conjecture: there exists
a finite graph `G` satisfying `G ↛ (K_k, K_ℓ)` and `G → (K_{k - 1}, K_{k - 1}, K_ℓ)`. -/
def AsymmetricThreeColorRamseyAt (k ℓ : ℕ) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    ¬ G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin k)) (⊤ : SimpleGraph (Fin ℓ)) ∧
    G.IsEdgeRamsey (fun i : Fin 3 ↦ (⊤ : SimpleGraph (Fin (![k - 1, k - 1, ℓ] i))))

/-- Definitional unfolding of `AsymmetricThreeColorRamseyAt`. -/
theorem asymmetricThreeColorRamseyAt_def (k ℓ : ℕ) :
    AsymmetricThreeColorRamseyAt k ℓ ↔
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        ¬ G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin k)) (⊤ : SimpleGraph (Fin ℓ)) ∧
        G.IsEdgeRamsey (fun i : Fin 3 ↦ (⊤ : SimpleGraph (Fin (![k - 1, k - 1, ℓ] i)))) :=
  Iff.rfl

/-- Characterization of `AsymmetricThreeColorRamseyAt`. -/
@[simp, grind =]
theorem asymmetricThreeColorRamseyAt_iff {k ℓ : ℕ} :
    AsymmetricThreeColorRamseyAt k ℓ ↔
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        ¬ G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin k)) (⊤ : SimpleGraph (Fin ℓ)) ∧
        G.IsEdgeRamsey (fun i : Fin 3 ↦ (⊤ : SimpleGraph (Fin (![k - 1, k - 1, ℓ] i)))) :=
  Iff.rfl

/-- Three-color asymmetric Ramsey conjecture: for all `2 ≤ ℓ ≤ k`,
`AsymmetricThreeColorRamseyAt k ℓ` holds. -/
def AsymmetricThreeColorRamseyConjecture : Prop :=
  ∀ ⦃k ℓ : ℕ⦄, 2 ≤ ℓ → ℓ ≤ k → AsymmetricThreeColorRamseyAt k ℓ

/-- Definitional unfolding of `AsymmetricThreeColorRamseyConjecture`. -/
theorem asymmetricThreeColorRamseyConjecture_def :
    AsymmetricThreeColorRamseyConjecture ↔
      ∀ ⦃k ℓ : ℕ⦄, 2 ≤ ℓ → ℓ ≤ k → AsymmetricThreeColorRamseyAt k ℓ := Iff.rfl

/-- Characterization of `AsymmetricThreeColorRamseyConjecture`. -/
theorem asymmetricThreeColorRamseyConjecture_iff :
    AsymmetricThreeColorRamseyConjecture ↔
      ∀ ⦃k ℓ : ℕ⦄, 2 ≤ ℓ → ℓ ≤ k → AsymmetricThreeColorRamseyAt k ℓ := Iff.rfl

/-- Instance predicate at `(k, ℓ)` for the shifted three-color Ramsey conjecture: there exists a
finite graph `G` satisfying `G ↛ (K_k, K_k, K_ℓ)` and `G → (K_{k + 1}, K_{k - 1}, K_ℓ)`. -/
def ShiftedThreeColorRamseyAt (k ℓ : ℕ) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    ¬ G.IsEdgeRamsey (fun i : Fin 3 ↦ (⊤ : SimpleGraph (Fin (![k, k, ℓ] i)))) ∧
    G.IsEdgeRamsey (fun i : Fin 3 ↦ (⊤ : SimpleGraph (Fin (![k + 1, k - 1, ℓ] i))))

/-- Definitional unfolding of `ShiftedThreeColorRamseyAt`. -/
theorem shiftedThreeColorRamseyAt_def (k ℓ : ℕ) :
    ShiftedThreeColorRamseyAt k ℓ ↔
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        ¬ G.IsEdgeRamsey (fun i : Fin 3 ↦ (⊤ : SimpleGraph (Fin (![k, k, ℓ] i)))) ∧
        G.IsEdgeRamsey (fun i : Fin 3 ↦ (⊤ : SimpleGraph (Fin (![k + 1, k - 1, ℓ] i)))) :=
  Iff.rfl

/-- Characterization of `ShiftedThreeColorRamseyAt`. -/
@[simp, grind =]
theorem shiftedThreeColorRamseyAt_iff {k ℓ : ℕ} :
    ShiftedThreeColorRamseyAt k ℓ ↔
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        ¬ G.IsEdgeRamsey (fun i : Fin 3 ↦ (⊤ : SimpleGraph (Fin (![k, k, ℓ] i)))) ∧
        G.IsEdgeRamsey (fun i : Fin 3 ↦ (⊤ : SimpleGraph (Fin (![k + 1, k - 1, ℓ] i)))) :=
  Iff.rfl

/-- Shifted three-color Ramsey conjecture: for all `2 ≤ ℓ ≤ k`,
`ShiftedThreeColorRamseyAt k ℓ` holds. -/
def ShiftedThreeColorRamseyConjecture : Prop :=
  ∀ ⦃k ℓ : ℕ⦄, 2 ≤ ℓ → ℓ ≤ k → ShiftedThreeColorRamseyAt k ℓ

/-- Definitional unfolding of `ShiftedThreeColorRamseyConjecture`. -/
theorem shiftedThreeColorRamseyConjecture_def :
    ShiftedThreeColorRamseyConjecture ↔
      ∀ ⦃k ℓ : ℕ⦄, 2 ≤ ℓ → ℓ ≤ k → ShiftedThreeColorRamseyAt k ℓ := Iff.rfl

/-- Characterization of `ShiftedThreeColorRamseyConjecture`. -/
theorem shiftedThreeColorRamseyConjecture_iff :
    ShiftedThreeColorRamseyConjecture ↔
      ∀ ⦃k ℓ : ℕ⦄, 2 ≤ ℓ → ℓ ≤ k → ShiftedThreeColorRamseyAt k ℓ := Iff.rfl

private lemma top_fin_two_isContained_of_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) : (⊤ : SimpleGraph (Fin 2)) ⊑ G := by
  refine ⟨⟨⟨![u, v], fun {i j} hij ↦ ?_⟩, fun i j hij ↦ ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact hadj | exact hadj.symm
  · fin_cases i <;> fin_cases j <;>
      first | rfl | exact (hadj.ne hij).elim | exact (hadj.ne hij.symm).elim

/-- Two-color Ramsey equivalence at `K_2`: `G → (K_k, K_2)` if and only if `K_k ⊑ G`. -/
theorem isEdgeRamsey₂_complete_two_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin k)) (⊤ : SimpleGraph (Fin 2)) ↔
      (⊤ : SimpleGraph (Fin k)) ⊑ G := by
  rw [SimpleGraph.isEdgeRamsey₂_iff]
  refine ⟨fun hR ↦ ?_, fun ⟨f⟩ C ↦ ?_⟩
  · let C₀ : G.EdgeLabeling (Fin 2) := fun _ ↦ 0
    have hno1 : ¬ ((⊤ : SimpleGraph (Fin 2)) ⊑ C₀.labelGraph 1) := by
      rintro ⟨f⟩
      obtain ⟨_, hcol⟩ := (EdgeLabeling.labelGraph_adj _ _).mp
        (f.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1))
      exact Fin.zero_ne_one hcol
    exact ((hR C₀).resolve_right hno1).trans
      (SimpleGraph.IsContained.of_le (EdgeLabeling.labelGraph_le C₀))
  · by_cases h1 : ∃ i j : Fin k, ∃ hij : i ≠ j, C.get (f i) (f j) (f.toHom.map_adj hij) = 1
    · obtain ⟨i, j, hij, hcol⟩ := h1
      exact Or.inr (top_fin_two_isContained_of_adj
        ((EdgeLabeling.labelGraph_adj _ _).mpr ⟨f.toHom.map_adj hij, hcol⟩))
    · push Not at h1
      refine Or.inl ⟨⟨⟨f, fun {i j} hij ↦ (EdgeLabeling.labelGraph_adj _ _).mpr
        ⟨f.toHom.map_adj hij, ?_⟩⟩, f.injective⟩⟩
      have hne1 := h1 i j hij
      have hlt : (C.get (f i) (f j) (f.toHom.map_adj hij)).1 < 2 :=
        Fin.is_lt (C.get (f i) (f j) (f.toHom.map_adj hij))
      have hne1' : (C.get (f i) (f j) (f.toHom.map_adj hij)).1 ≠ 1 := fun h ↦ hne1 (Fin.ext h)
      change C.get (f i) (f j) (f.toHom.map_adj hij) = 0
      exact Fin.ext (by omega)

/-- Three-color Ramsey reduction at `K_2`: `G → (K_a, K_b, K_2)` if and only if
`G → (K_a, K_b)`. -/
theorem isEdgeRamsey_three_complete_two_iff {V : Type*} {G : SimpleGraph V} {a b : ℕ} :
    G.IsEdgeRamsey (fun i : Fin 3 ↦ (⊤ : SimpleGraph (Fin (![a, b, 2] i)))) ↔
      G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin a)) (⊤ : SimpleGraph (Fin b)) := by
  rw [SimpleGraph.isEdgeRamsey_iff, SimpleGraph.isEdgeRamsey₂_iff]
  refine ⟨fun hR C ↦ ?_, fun hR C ↦ ?_⟩
  · let C' : G.EdgeLabeling (Fin 3) := C.compRight Fin.castSucc
    obtain ⟨i, hi⟩ := hR C'
    fin_cases i
    · change (⊤ : SimpleGraph (Fin a)) ⊑ C'.labelGraph (Fin.castSucc 0) at hi
      rw [EdgeLabeling.labelGraph_compRight_of_injective C (@Fin.castSucc_injective 2) 0] at hi
      exact Or.inl hi
    · change (⊤ : SimpleGraph (Fin b)) ⊑ C'.labelGraph (Fin.castSucc 1) at hi
      rw [EdgeLabeling.labelGraph_compRight_of_injective C (@Fin.castSucc_injective 2) 1] at hi
      exact Or.inr hi
    · change (⊤ : SimpleGraph (Fin 2)) ⊑ C'.labelGraph 2 at hi
      obtain ⟨f⟩ := hi
      obtain ⟨he, hcol⟩ := (EdgeLabeling.labelGraph_adj _ _).mp
        (f.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1))
      have hlt : (C ⟨s(f 0, f 1), he⟩).1 < 2 := Fin.is_lt (C ⟨s(f 0, f 1), he⟩)
      have hval : (C ⟨s(f 0, f 1), he⟩).1 = 2 := by
        simpa [C', EdgeLabeling.compRight_apply] using congrArg Fin.val hcol
      omega
  · by_cases h2 : ∃ e : G.edgeSet, C e = 2
    · obtain ⟨⟨e, he⟩, hcol⟩ := h2
      induction e using Sym2.inductionOn with | hf u v =>
      exact ⟨2, top_fin_two_isContained_of_adj ((EdgeLabeling.labelGraph_adj u v).mpr ⟨he, hcol⟩)⟩
    · push Not at h2
      let C₂ : G.EdgeLabeling (Fin 2) := fun e ↦ if C e = 0 then 0 else 1
      have hle0 : C₂.labelGraph 0 ≤ C.labelGraph 0 := by
        intro x y hxy
        obtain ⟨hadj, hcol⟩ := (EdgeLabeling.labelGraph_adj x y).mp hxy
        refine (EdgeLabeling.labelGraph_adj x y).mpr ⟨hadj, ?_⟩
        dsimp only [C₂] at hcol
        split_ifs at hcol with hc0
        · exact hc0
        · exact (Fin.zero_ne_one hcol.symm).elim
      have hle1 : C₂.labelGraph 1 ≤ C.labelGraph 1 := by
        intro x y hxy
        obtain ⟨hadj, hcol⟩ := (EdgeLabeling.labelGraph_adj x y).mp hxy
        refine (EdgeLabeling.labelGraph_adj x y).mpr ⟨hadj, ?_⟩
        dsimp only [C₂] at hcol
        split_ifs at hcol with hc0
        · exact (Fin.zero_ne_one hcol).elim
        · have hne2 : C ⟨s(x, y), hadj⟩ ≠ 2 := h2 ⟨s(x, y), hadj⟩
          have hlt3 : (C ⟨s(x, y), hadj⟩).1 < 3 := (C _).2
          have hne0' : (C ⟨s(x, y), hadj⟩).1 ≠ 0 := fun h ↦ hc0 (Fin.ext h)
          have hne2' : (C ⟨s(x, y), hadj⟩).1 ≠ 2 := fun h ↦ hne2 (Fin.ext h)
          exact Fin.ext (by omega)
      rcases hR C₂ with h0 | h1
      · exact ⟨0, h0.trans (SimpleGraph.IsContained.of_le hle0)⟩
      · exact ⟨1, h1.trans (SimpleGraph.IsContained.of_le hle1)⟩

/-- Unconditional `ℓ = 2` case of `AsymmetricThreeColorRamseyConjecture`, proved from
`nesetril_rodl_clique_free_ramsey`, for every `2 ≤ k`. -/
theorem nesetril_rodl_threeColor_ramsey_two {k : ℕ} (hk : 2 ≤ k) :
    AsymmetricThreeColorRamseyAt k 2 := by
  obtain ⟨n, G, hfree, hR⟩ := nesetril_rodl_clique_free_ramsey hk
  exact ⟨n, G, mt isEdgeRamsey₂_complete_two_iff.mp hfree,
    isEdgeRamsey_three_complete_two_iff.mpr hR⟩

private lemma two_mul_add_two_le_two_pow {m : ℕ} (hm : 3 ≤ m) : 2 * m + 2 ≤ 2 ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => decide
  | succ d ih =>
    have hpow : 2 ^ (3 + (d + 1)) = 2 ^ (3 + d) + 2 ^ (3 + d) := by
      rw [show 3 + (d + 1) = (3 + d) + 1 by ring, pow_succ]; ring
    have h8 : 8 ≤ 2 ^ (3 + d) := (show 8 = 2 ^ 3 by decide) ▸
      Nat.pow_le_pow_right (by decide) (by omega)
    have hid := ih (by omega)
    omega

private lemma add_one_lt_cliqueRamsey_self {k : ℕ} (hk : 3 ≤ k) :
    k + 1 < SimpleGraph.cliqueRamsey k k := by
  by_cases hk3 : k = 3
  · subst hk3; rw [SimpleGraph.cliqueRamsey_three_three]; decide
  · by_cases hk5 : k ≤ 5
    · have h4 : 4 ≤ k := by omega
      have h9 : 9 ≤ SimpleGraph.cliqueRamsey k k := by
        simpa [SimpleGraph.cliqueRamsey_four_three] using
          SimpleGraph.cliqueRamsey_mono h4 (by omega : 3 ≤ k)
      omega
    · have hk6 : 6 ≤ k := by omega
      have hm : 3 ≤ k / 2 := by omega
      have hle : k + 1 ≤ 2 ^ (k / 2) := (by omega : k + 1 ≤ 2 * (k / 2) + 2).trans
        (two_mul_add_two_le_two_pow hm)
      exact lt_of_le_of_lt hle (SimpleGraph.two_pow_div_two_lt_cliqueRamsey hk)

/-- Unconditional `ℓ = 2` case of `ShiftedThreeColorRamseyConjecture`, proved using
`⊥ : SimpleGraph (Fin 1)` at `k = 2` and
`exists_graph_not_isEdgeRamsey₂_and_forall_le_isEdgeRamsey₂` with `k + 1 < cliqueRamsey k k`
for `3 ≤ k`. -/
theorem shifted_threeColor_ramsey_two {k : ℕ} (hk : 2 ≤ k) :
    ShiftedThreeColorRamseyAt k 2 := by
  by_cases hk2 : k = 2
  · subst hk2
    refine ⟨1, (⊥ : SimpleGraph (Fin 1)), ?_, ?_⟩
    · rw [isEdgeRamsey_three_complete_two_iff, SimpleGraph.isEdgeRamsey₂_iff]
      intro hR
      rcases hR (fun _ ↦ 0) with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ <;>
        exact absurd (Subsingleton.elim (f 0) (f 1)) (f.injective.ne (by decide))
    · rw [isEdgeRamsey_three_complete_two_iff, SimpleGraph.isEdgeRamsey₂_iff]
      intro _
      exact Or.inr ⟨⟨⟨fun _ ↦ 0, fun {a b} hab ↦ (hab (Fin.ext (by omega))).elim⟩,
        fun _ _ _ ↦ Fin.ext (by omega)⟩⟩
  · have hk3 : 3 ≤ k := by omega
    obtain ⟨n, G, hnot, hforall⟩ :=
      exists_graph_not_isEdgeRamsey₂_and_forall_le_isEdgeRamsey₂ hk3 le_rfl
    have hlt := add_one_lt_cliqueRamsey_self hk3
    exact ⟨n, G, mt isEdgeRamsey_three_complete_two_iff.mp hnot,
      isEdgeRamsey_three_complete_two_iff.mpr (hforall (k + 1) (by omega))⟩

/-! ### 7. Concrete `k = 3`, `s = 5` Non-Vacuity Check -/

/-- Concrete `k = 3`, `s = 5 = cliqueRamsey 3 3 - 1` non-vacuity sanity check verifying
`exists_graph_not_isEdgeRamsey₂_diag_and_isEdgeRamsey₂`,
`not_isRamseyEquivalent₂_diag_asymmetric.{0}`, `nesetril_rodl_clique_free_ramsey`, and
`shifted_threeColor_ramsey_two`. -/
theorem nonvacuity_mainResults_three_five :
    SimpleGraph.cliqueRamsey 3 3 - 1 = 5 ∧
      (∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        ¬ G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)) ∧
        G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin 5)) (⊤ : SimpleGraph (Fin 2))) ∧
      ¬ IsRamseyEquivalent₂.{0}
        (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3))
        (⊤ : SimpleGraph (Fin 5)) (⊤ : SimpleGraph (Fin 2)) ∧
      (∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ G) ∧
        G.IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))) ∧
      ShiftedThreeColorRamseyAt 3 2 := by
  have hs5 : SimpleGraph.cliqueRamsey 3 3 - 1 = 5 := by
    rw [SimpleGraph.cliqueRamsey_three_three]
  refine ⟨hs5, ?_, ?_, nesetril_rodl_clique_free_ramsey (k := 3) (by decide),
    shifted_threeColor_ramsey_two (k := 3) (by decide)⟩
  · obtain ⟨n, G, hnot, hR⟩ :=
      exists_graph_not_isEdgeRamsey₂_diag_and_isEdgeRamsey₂ (k := 3) (by decide)
    rw [hs5] at hR
    exact ⟨n, G, hnot, hR⟩
  · exact not_isRamseyEquivalent₂_diag_asymmetric.{0} (k := 3) (by decide) (by rw [hs5])

end Papers.arxiv_2511_02963

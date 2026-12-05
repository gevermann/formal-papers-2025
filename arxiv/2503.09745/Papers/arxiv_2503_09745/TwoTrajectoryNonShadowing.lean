module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Katić, Darko Milinković,
   "Shadowing property on hyperspace of continua induced by Morse gradient system",
   arXiv:2503.09745v3, https://arxiv.org/abs/2503.09745v3, DOI:
   https://doi.org/10.1016/j.topol.2025.109693. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09745.TrajectorySubcontinua

/-!
# Non-Shadowing Criterion for Two Connecting Trajectories

This module formalizes Steps 2–4 of Theorem 5 (Theorem 1) from Jelena Katić and Darko
Milinković, *"Shadowing property on hyperspace of continua induced by Morse gradient system"*
(`arXiv:2503.09745`, 2026).

Given a homeomorphism $f : M \simeq_t M$ on a compact metric space $M$, a continuous Lyapunov
function $F : M \to \mathbb{R}$ ($F(f(x)) \le F(x)$), and two disjoint trajectories
$\gamma_1, \gamma_2 : \mathbb{R} \to M$ satisfying $f(\gamma_i(t)) = \gamma_i(t + 1)$,
$\gamma_i(-\infty) = p$, $\gamma_i(+\infty) = q$, and strict decrease of $F \circ \gamma_i$,
the induced homeomorphism $C(f)$ on `TopologicalSpace.Subcontinuum M` fails to have the
two-sided shadowing property.

## Main declarations

- `Papers.arxiv_2503_09745.not_hasTwoSidedShadowing_of_two_connecting_trajectories`:
  Steps 2–4 of Theorem 5 (Eq. (6), Eq. (7), Eq. (8)).

## Source correspondence

Corresponds to `katic-milinkovic-2nd-revision.tex`:
- Section 3, Steps 2–4 (Eq. (6), Eq. (7), Eq. (8)):
  `not_hasTwoSidedShadowing_of_two_connecting_trajectories`.
-/

public section

namespace Papers.arxiv_2503_09745

open Filter Metric Set Topology
open scoped Topology

section Helpers

private lemma strictAnti_energy_bounds {M : Type*} [TopologicalSpace M] {F : M → ℝ}
    (hF : Continuous F) {p q : M} {γ : ℝ → M}
    (hbot : Tendsto γ atBot (𝓝 p)) (htop : Tendsto γ atTop (𝓝 q))
    (hanti : StrictAnti (F ∘ γ)) (t : ℝ) :
    F q < F (γ t) ∧ F (γ t) < F p := by
  refine ⟨lt_of_le_of_ne (le_of_tendsto (hF.continuousAt.tendsto.comp htop)
      (eventually_ge_atTop t |>.mono fun _ hs ↦ hanti.antitone hs)) (fun h ↦ ?_),
    lt_of_le_of_ne (ge_of_tendsto (hF.continuousAt.tendsto.comp hbot)
      (eventually_le_atBot t |>.mono fun _ hs ↦ hanti.antitone hs)) (fun h ↦ ?_)⟩
  · have h1 : F (γ (t + 1)) < F (γ t) := hanti (lt_add_one t)
    have h2 : F q ≤ F (γ (t + 1)) := le_of_tendsto (hF.continuousAt.tendsto.comp htop)
      (eventually_ge_atTop (t + 1) |>.mono fun _ hs ↦ hanti.antitone hs)
    linarith
  · have h1 : F (γ t) < F (γ (t - 1)) := hanti (sub_one_lt t)
    have h2 : F (γ (t - 1)) ≤ F p := ge_of_tendsto (hF.continuousAt.tendsto.comp hbot)
      (eventually_le_atBot (t - 1) |>.mono fun _ hs ↦ hanti.antitone hs)
    linarith

private lemma trajectory_band_nonempty {M : Type*} [TopologicalSpace M] {F : M → ℝ}
    (hF : Continuous F) {p q : M} {γ : ℝ → M} (hγ : Continuous γ)
    (hbot : Tendsto γ atBot (𝓝 p)) (htop : Tendsto γ atTop (𝓝 q))
    {lo hi : ℝ} (hlo : F q < lo) (hle : lo ≤ hi) (hhi : hi < F p) :
    (((trajectoryClosureSubcontinuum hγ hbot htop : TopologicalSpace.Subcontinuum M) : Set M) ∩
      {x : M | lo ≤ F x ∧ F x ≤ hi}).Nonempty := by
  obtain ⟨t₁, ht₁⟩ := Filter.eventually_atBot.mp
    ((hF.continuousAt.tendsto.comp hbot) (Ioi_mem_nhds hhi))
  obtain ⟨t₂, ht₂⟩ := Filter.eventually_atTop.mp
    ((hF.continuousAt.tendsto.comp htop) (Iio_mem_nhds hlo))
  set T := max (|t₁| + 1) (|t₂| + 1)
  have hT₁ : -T ≤ t₁ := by
    have : |t₁| + 1 ≤ T := le_max_left _ _
    linarith [neg_abs_le t₁]
  have hT₂ : t₂ ≤ T := by
    have : |t₂| + 1 ≤ T := le_max_right _ _
    linarith [le_abs_self t₂]
  have h1 : hi < F (γ (-T)) := ht₁ (-T) hT₁
  have h2 : F (γ T) < lo := ht₂ T hT₂
  have hmem_Icc : (lo + hi) / 2 ∈ Icc (F (γ T)) (F (γ (-T))) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc'
    (by linarith [show 0 ≤ T by positivity] : -T ≤ T)
    (hF.comp hγ).continuousOn hmem_Icc
  dsimp only [Function.comp_apply] at ht₀
  have hmemΓ : γ t₀ ∈ (trajectoryClosureSubcontinuum hγ hbot htop : Set M) := by
    rw [coe_trajectoryClosureSubcontinuum]
    exact Or.inl ⟨t₀, rfl⟩
  exact ⟨γ t₀, hmemΓ, by linarith, by linarith⟩

private lemma stay_in_band_D {M : Type*} [MetricSpace M] (f : M ≃ₜ M) {F : M → ℝ}
    (hF_anti : ∀ x : M, F (f x) ≤ F x) {U_X D D_other : Set M} {ε a_bot b₁'' : ℝ}
    (h_stays : ∀ x ∈ Metric.thickening ε D, f x ∉ Metric.thickening ε D_other)
    (h_band : ∀ x ∈ U_X, a_bot < F x → F x < b₁'' →
      x ∈ Metric.thickening ε D ∨ x ∈ Metric.thickening ε D_other)
    {x : M} (hx_U : ∀ j : ℕ, (f ^ j) x ∈ U_X) {k : ℕ}
    (hk_D : (f ^ k) x ∈ Metric.thickening ε D) (hk_lt : F ((f ^ k) x) < b₁'')
    {m : ℕ} (hm : k ≤ m) (hm_gt : a_bot < F ((f ^ m) x)) :
    (f ^ m) x ∈ Metric.thickening ε D := by
  have hF_pow_anti : ∀ (r : ℕ) (z : M), F ((f ^ r) z) ≤ F z := fun r z ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', Homeomorph.mul_apply]
      exact (hF_anti ((f ^ r) z)).trans ih
  have h_ind : ∀ d : ℕ, k + d ≤ m → (f ^ (k + d)) x ∈ Metric.thickening ε D := by
    intro d hd
    induction d with
    | zero => simpa using hk_D
    | succ d ih =>
      have hstep : (f ^ (k + (d + 1))) x = f ((f ^ (k + d)) x) := by
        rw [← add_assoc, pow_succ', Homeomorph.mul_apply]
      have hD_d : (f ^ (k + d)) x ∈ Metric.thickening ε D := ih (by omega)
      have hnotD_other : (f ^ (k + (d + 1))) x ∉ Metric.thickening ε D_other := by
        rw [hstep]
        exact h_stays _ hD_d
      have hF_hi : F ((f ^ (k + (d + 1))) x) < b₁'' := by
        have : (f ^ (k + (d + 1))) x = (f ^ (d + 1)) ((f ^ k) x) := by
          rw [add_comm, pow_add, Homeomorph.mul_apply]
        rw [this]
        exact (hF_pow_anti (d + 1) _).trans_lt hk_lt
      have hF_lo : a_bot < F ((f ^ (k + (d + 1))) x) := by
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hd
        have hm_eq : (f ^ m) x = (f ^ r) ((f ^ (k + (d + 1))) x) := by
          rw [hr, add_comm (k + (d + 1)) r, pow_add, Homeomorph.mul_apply]
        have hle : F ((f ^ m) x) ≤ F ((f ^ (k + (d + 1))) x) := by
          rw [hm_eq]
          exact hF_pow_anti r _
        linarith
      rcases h_band _ (hx_U (k + (d + 1))) hF_lo hF_hi with h1 | h2
      · exact h1
      · exact (hnotD_other h2).elim
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact h_ind d le_rfl

private lemma mem_band_of_mem_thickening_A {M : Type*} [MetricSpace M] {F : M → ℝ}
    {A : Set M} {ε δ_F η_F a_bot a₁''' b₁''' b₁'' : ℝ}
    (hA_bd : ∀ y ∈ A, a₁''' ≤ F y ∧ F y ≤ b₁''')
    (hε_δF : ε ≤ δ_F)
    (hF_uc : ∀ ⦃a b : M⦄, dist a b < δ_F → dist (F a) (F b) < η_F)
    (h1 : η_F ≤ a₁''' - a_bot) (h2 : η_F ≤ b₁'' - b₁''')
    {x : M} (hx : x ∈ Metric.thickening ε A) :
    a_bot < F x ∧ F x < b₁'' := by
  obtain ⟨y, hyA, hxy⟩ := Metric.mem_thickening_iff.mp hx
  obtain ⟨hy_lo, hy_hi⟩ := hA_bd y hyA
  have hxy_δ : dist x y < δ_F := hxy.trans_le hε_δF
  have habs := abs_lt.mp (by simpa [Real.dist_eq] using hF_uc hxy_δ)
  exact ⟨by linarith [habs.1, habs.2], by linarith [habs.1, habs.2]⟩

end Helpers

section NonShadowing

variable {M : Type*} [MetricSpace M]

/-- If a homeomorphism $f : M \simeq_t M$ on a compact metric space admits a continuous Lyapunov
function $F : M \to \mathbb{R}$ ($F(f(x)) \le F(x)$), fixed points $f(p) = p$ and $f(q) = q$,
and two continuous curves $\gamma_1, \gamma_2 : \mathbb{R} \to M$ with disjoint ranges satisfying
$f(\gamma_i(t)) = \gamma_i(t + 1)$, $\gamma_i(-\infty) = p$, $\gamma_i(+\infty) = q$, and strict
decrease of $F \circ \gamma_i$, then the induced homeomorphism $C(f)$ on
`TopologicalSpace.Subcontinuum M` does not have the two-sided shadowing property. -/
theorem not_hasTwoSidedShadowing_of_two_connecting_trajectories [CompactSpace M]
    (f : M ≃ₜ M) {F : M → ℝ} (hF : Continuous F)
    {p q : M} (hfp : f p = p) (hfq : f q = q)
    (hF_anti : ∀ x : M, F (f x) ≤ F x)
    {γ₁ γ₂ : ℝ → M} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hγ₁_step : ∀ t : ℝ, f (γ₁ t) = γ₁ (t + 1))
    (hγ₂_step : ∀ t : ℝ, f (γ₂ t) = γ₂ (t + 1))
    (hγ₁_bot : Tendsto γ₁ atBot (𝓝 p)) (hγ₁_top : Tendsto γ₁ atTop (𝓝 q))
    (hγ₂_bot : Tendsto γ₂ atBot (𝓝 p)) (hγ₂_top : Tendsto γ₂ atTop (𝓝 q))
    (hγ₁_anti : StrictAnti (F ∘ γ₁)) (hγ₂_anti : StrictAnti (F ∘ γ₂))
    (hdisj : Disjoint (Set.range γ₁) (Set.range γ₂)) :
    ¬ Dynamics.HasTwoSidedShadowing (TopologicalSpace.Subcontinuum.mapHomeomorph f) := by
  classical
  -- Step 1: full trajectory closures Γ₁, Γ₂ and X₀ = Γ₁ ∪ Γ₂ ∈ C(M).
  let Γ₁ := trajectoryClosureSubcontinuum hγ₁ hγ₁_bot hγ₁_top
  let Γ₂ := trajectoryClosureSubcontinuum hγ₂ hγ₂_bot hγ₂_top
  have hp_mem_Γ₁ : p ∈ (Γ₁ : Set M) := by simp [Γ₁, coe_trajectoryClosureSubcontinuum]
  have hp_mem_Γ₂ : p ∈ (Γ₂ : Set M) := by simp [Γ₂, coe_trajectoryClosureSubcontinuum]
  have hq_mem_Γ₁ : q ∈ (Γ₁ : Set M) := by simp [Γ₁, coe_trajectoryClosureSubcontinuum]
  have hq_mem_Γ₂ : q ∈ (Γ₂ : Set M) := by simp [Γ₂, coe_trajectoryClosureSubcontinuum]
  have hp_inter : ((Γ₁ : Set M) ∩ (Γ₂ : Set M)).Nonempty := ⟨p, hp_mem_Γ₁, hp_mem_Γ₂⟩
  let X₀ := subcontinuumUnion Γ₁ Γ₂ hp_inter
  have hX₀_coe : (X₀ : Set M) = (Γ₁ : Set M) ∪ (Γ₂ : Set M) := by
    dsimp [X₀]; exact coe_subcontinuumUnion Γ₁ Γ₂ hp_inter
  -- Step 2: energy levels a = F(q) < a_low < a_bot < a₁''' < a₁'' < b₁''' < b₁'' < b₁' < b = F(p).
  set a := F q
  set b := F p
  have ha_lt_Fγ₁ : ∀ t : ℝ, a < F (γ₁ t) := fun t ↦
    (strictAnti_energy_bounds hF hγ₁_bot hγ₁_top hγ₁_anti t).1
  have ha_lt_Fγ₂ : ∀ t : ℝ, a < F (γ₂ t) := fun t ↦
    (strictAnti_energy_bounds hF hγ₂_bot hγ₂_top hγ₂_anti t).1
  have hFγ₁_lt_b : ∀ t : ℝ, F (γ₁ t) < b := fun t ↦
    (strictAnti_energy_bounds hF hγ₁_bot hγ₁_top hγ₁_anti t).2
  have hFγ₂_lt_b : ∀ t : ℝ, F (γ₂ t) < b := fun t ↦
    (strictAnti_energy_bounds hF hγ₂_bot hγ₂_top hγ₂_anti t).2
  have hab : a < b := (ha_lt_Fγ₁ 0).trans (hFγ₁_lt_b 0)
  set b₁'' := (a + 3 * b) / 4
  set b₁' := (a + 4 * b) / 5
  have hb₁''_lt_b₁' : b₁'' < b₁' := by dsimp [b₁'', b₁']; linarith
  have hb₁'_lt_b : b₁' < b := by dsimp [b₁']; linarith
  have hb₁''_lt_b : b₁'' < b := hb₁''_lt_b₁'.trans hb₁'_lt_b
  -- Choose a₁'' so that F(f(y)) > a₁'' for all y ∈ X₀ ∩ {F ≥ b₁''} (Eq. (6)).
  let C_top : Set M := (X₀ : Set M) ∩ {x : M | b₁'' ≤ F x}
  have hC_top_comp : IsCompact C_top :=
    X₀.isCompact.inter_right (isClosed_le continuous_const hF)
  have hC_top_ne : C_top.Nonempty := ⟨p, by rw [hX₀_coe]; exact Or.inl hp_mem_Γ₁, hb₁''_lt_b.le⟩
  have hC_top_gt_a : ∀ y ∈ C_top, a < F (f y) := by
    rintro y ⟨hyX₀, hyF⟩
    rw [hX₀_coe] at hyX₀
    have hyF' : b₁'' ≤ F y := hyF
    rcases hyX₀ with hyΓ₁ | hyΓ₂
    · rw [coe_trajectoryClosureSubcontinuum] at hyΓ₁
      rcases hyΓ₁ with ⟨t, rfl⟩ | rfl | rfl
      · rw [hγ₁_step t]; exact ha_lt_Fγ₁ (t + 1)
      · rw [hfp]; exact hab
      · dsimp only [a, b₁''] at hyF' ⊢; linarith
    · rw [coe_trajectoryClosureSubcontinuum] at hyΓ₂
      rcases hyΓ₂ with ⟨t, rfl⟩ | rfl | rfl
      · rw [hγ₂_step t]; exact ha_lt_Fγ₂ (t + 1)
      · rw [hfp]; exact hab
      · dsimp only [a, b₁''] at hyF' ⊢; linarith
  obtain ⟨y_min, hy_min_mem, hy_min_le⟩ :=
    hC_top_comp.exists_isMinOn hC_top_ne (hF.comp f.continuous).continuousOn
  set m_top := min b₁'' (F (f y_min))
  have ha_lt_m_top : a < m_top :=
    lt_min (by dsimp [b₁'']; linarith) (hC_top_gt_a y_min hy_min_mem)
  set a_low := (4 * a + m_top) / 5
  set a_bot := (3 * a + 2 * m_top) / 5
  set a₁''' := (2 * a + 3 * m_top) / 5
  set a₁'' := (a + 4 * m_top) / 5
  have ha_lt_alow : a < a_low := by dsimp [a_low]; linarith
  have halow_lt_abot : a_low < a_bot := by dsimp [a_low, a_bot]; linarith
  have habot_lt_a₁''' : a_bot < a₁''' := by dsimp [a_bot, a₁''']; linarith
  have ha₁'''_lt_a₁'' : a₁''' < a₁'' := by dsimp [a₁''', a₁'']; linarith
  have ha₁''_lt_b₁'' : a₁'' < b₁'' := by
    have : m_top ≤ b₁'' := min_le_left _ _
    dsimp [a₁'']
    linarith
  set b₁''' := (a₁'' + b₁'') / 2
  have ha₁''_lt_b₁''' : a₁'' < b₁''' := by dsimp [b₁''']; linarith
  have hb₁'''_lt_b₁'' : b₁''' < b₁'' := by dsimp [b₁''']; linarith
  have ha₁''_lt_Ff : ∀ y ∈ C_top, a₁'' < F (f y) := fun y hy ↦ by
    have h1 : a₁'' < m_top := by dsimp [a₁'']; linarith
    exact lt_of_lt_of_le h1 ((min_le_right _ _).trans (isMinOn_iff.mp hy_min_le y hy))
  -- Compact disjoint bands Aᵢ = Γᵢ ∩ [a₁''', b₁'''] and extended traps Dᵢ = Γᵢ ∩ [a_low, b₁'].
  let A₁ : Set M := (Γ₁ : Set M) ∩ {x : M | a₁''' ≤ F x ∧ F x ≤ b₁'''}
  let A₂ : Set M := (Γ₂ : Set M) ∩ {x : M | a₁''' ≤ F x ∧ F x ≤ b₁'''}
  let D₁ : Set M := (Γ₁ : Set M) ∩ {x : M | a_low ≤ F x ∧ F x ≤ b₁'}
  let D₂ : Set M := (Γ₂ : Set M) ∩ {x : M | a_low ≤ F x ∧ F x ≤ b₁'}
  have hA₁_sub_D₁ : A₁ ⊆ D₁ := fun _ ⟨hΓ, hlo, hhi⟩ ↦
    ⟨hΓ, halow_lt_abot.le.trans (habot_lt_a₁'''.le.trans hlo),
      hhi.trans (hb₁'''_lt_b₁''.le.trans hb₁''_lt_b₁'.le)⟩
  have hA₂_sub_D₂ : A₂ ⊆ D₂ := fun _ ⟨hΓ, hlo, hhi⟩ ↦
    ⟨hΓ, halow_lt_abot.le.trans (habot_lt_a₁'''.le.trans hlo),
      hhi.trans (hb₁'''_lt_b₁''.le.trans hb₁''_lt_b₁'.le)⟩
  have hband_comp : ∀ Γ : TopologicalSpace.Subcontinuum M, ∀ lo hi : ℝ,
      IsCompact ((Γ : Set M) ∩ {x : M | lo ≤ F x ∧ F x ≤ hi}) := fun Γ _ _ ↦
    Γ.isCompact.inter_right
      ((isClosed_le continuous_const hF).inter (isClosed_le hF continuous_const))
  have hA₁_comp : IsCompact A₁ := hband_comp Γ₁ a₁''' b₁'''
  have hA₂_comp : IsCompact A₂ := hband_comp Γ₂ a₁''' b₁'''
  have hD₁_comp : IsCompact D₁ := hband_comp Γ₁ a_low b₁'
  have hD₂_comp : IsCompact D₂ := hband_comp Γ₂ a_low b₁'
  have ha₁'''_lt_b₁''' : a₁''' ≤ b₁''' := (ha₁'''_lt_a₁''.trans ha₁''_lt_b₁''').le
  have hb₁'''_lt_b : b₁''' < b := hb₁'''_lt_b₁''.trans hb₁''_lt_b
  have ha_lt_a₁''' : a < a₁''' := ha_lt_alow.trans (halow_lt_abot.trans habot_lt_a₁''')
  have hA₁_ne : A₁.Nonempty :=
    trajectory_band_nonempty hF hγ₁ hγ₁_bot hγ₁_top ha_lt_a₁''' ha₁'''_lt_b₁''' hb₁'''_lt_b
  have hA₂_ne : A₂.Nonempty :=
    trajectory_band_nonempty hF hγ₂ hγ₂_bot hγ₂_top ha_lt_a₁''' ha₁'''_lt_b₁''' hb₁'''_lt_b
  have hD₁_ne : D₁.Nonempty := hA₁_ne.mono hA₁_sub_D₁
  have hD₂_ne : D₂.Nonempty := hA₂_ne.mono hA₂_sub_D₂
  have hD_disj : Disjoint D₁ D₂ := by
    rw [Set.disjoint_left]
    rintro x ⟨hx₁, _, _⟩ ⟨hx₂, _, _⟩
    rw [coe_trajectoryClosureSubcontinuum] at hx₁ hx₂
    rcases hx₁ with h1 | rfl | rfl
    · rcases hx₂ with h2 | rfl | rfl
      · exact Set.disjoint_left.mp hdisj h1 h2
      · linarith
      · linarith
    · linarith
    · linarith
  -- Choose uniform continuity moduli for F and f on compact M.
  set η_F := min (min (a_bot - a_low) (min (a₁''' - a_bot) (a₁'' - a₁''')))
    (min (b₁'' - b₁''') (b₁' - b₁''))
  have hη_F : 0 < η_F := by positivity
  obtain ⟨δ_F, hδ_F, hF_uc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hF) η_F hη_F
  have hfD₁_disj_D₂ : Disjoint (f '' D₁) D₂ := by
    rw [Set.disjoint_left]
    rintro _ ⟨y, ⟨hyΓ₁, _, hyF₂⟩, rfl⟩ ⟨hy₂, _, _⟩
    have hfy_Γ₁ : f y ∈ (Γ₁ : Set M) := by
      rw [coe_trajectoryClosureSubcontinuum] at hyΓ₁ ⊢
      rcases hyΓ₁ with ⟨t, rfl⟩ | rfl | rfl
      · exact Or.inl ⟨t + 1, (hγ₁_step t).symm⟩
      · exact Or.inr (Or.inl hfp)
      · exact Or.inr (Or.inr hfq)
    exact Set.disjoint_left.mp hD_disj ⟨hfy_Γ₁, by linarith, (hF_anti y).trans hyF₂⟩
      ⟨hy₂, by linarith, by linarith⟩
  have hfD₂_disj_D₁ : Disjoint (f '' D₂) D₁ := by
    rw [Set.disjoint_left]
    rintro _ ⟨y, ⟨hyΓ₂, _, hyF₂⟩, rfl⟩ ⟨hy₁, _, _⟩
    have hfy_Γ₂ : f y ∈ (Γ₂ : Set M) := by
      rw [coe_trajectoryClosureSubcontinuum] at hyΓ₂ ⊢
      rcases hyΓ₂ with ⟨t, rfl⟩ | rfl | rfl
      · exact Or.inl ⟨t + 1, (hγ₂_step t).symm⟩
      · exact Or.inr (Or.inl hfp)
      · exact Or.inr (Or.inr hfq)
    exact Set.disjoint_left.mp hD_disj ⟨hy₁, by linarith, by linarith⟩
      ⟨hfy_Γ₂, by linarith, (hF_anti y).trans hyF₂⟩
  obtain ⟨⟨u₁, u₂⟩, ⟨hu₁, hu₂⟩, hu_min⟩ :=
    (hD₁_comp.prod hD₂_comp).exists_isMinOn (hD₁_ne.prod hD₂_ne) continuous_dist.continuousOn
  have hd_A : 0 < dist u₁ u₂ := dist_pos.mpr fun h ↦ Set.disjoint_left.mp hD_disj hu₁ (h ▸ hu₂)
  obtain ⟨⟨v₁, v₂⟩, ⟨hv₁, hv₂⟩, hv_min⟩ :=
    ((hD₁_comp.image f.continuous).prod hD₂_comp).exists_isMinOn
      ((hD₁_ne.image f).prod hD₂_ne) continuous_dist.continuousOn
  have hd_f₁ : 0 < dist v₁ v₂ :=
    dist_pos.mpr fun h ↦ Set.disjoint_left.mp hfD₁_disj_D₂ hv₁ (h ▸ hv₂)
  obtain ⟨⟨w₁, w₂⟩, ⟨hw₁, hw₂⟩, hw_min⟩ :=
    ((hD₂_comp.image f.continuous).prod hD₁_comp).exists_isMinOn
      ((hD₂_ne.image f).prod hD₁_ne) continuous_dist.continuousOn
  have hd_f₂ : 0 < dist w₁ w₂ :=
    dist_pos.mpr fun h ↦ Set.disjoint_left.mp hfD₂_disj_D₁ hw₁ (h ▸ hw₂)
  obtain ⟨δ_f₁, hδ_f₁, hf_uc₁⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (dist v₁ v₂ / 2) (half_pos hd_f₁)
  obtain ⟨δ_f₂, hδ_f₂, hf_uc₂⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (dist w₁ w₂ / 2) (half_pos hd_f₂)
  -- Open neighborhood of C_top where F(f(x)) > a₁''.
  let U_jump : Set M := {x : M | a₁'' < F (f x)}
  have hU_jump_open : IsOpen U_jump := isOpen_lt continuous_const (hF.comp f.continuous)
  have hr_jump_ex : ∃ r > 0, Metric.thickening r C_top ⊆ U_jump := by
    by_cases hcompl : U_jumpᶜ.Nonempty
    · obtain ⟨⟨c, z⟩, ⟨hc, hz⟩, hcz_min⟩ :=
        (hC_top_comp.prod hU_jump_open.isClosed_compl.isCompact).exists_isMinOn
          (hC_top_ne.prod hcompl) continuous_dist.continuousOn
      have hcz_pos : 0 < dist c z := dist_pos.mpr fun h ↦ hz (h ▸ ha₁''_lt_Ff c hc)
      refine ⟨dist c z, hcz_pos, fun x hx ↦ by_contra fun hxU ↦ ?_⟩
      obtain ⟨c', hc', hxc'⟩ := Metric.mem_thickening_iff.mp hx
      have hle : dist c z ≤ dist c' x := isMinOn_iff.mp hcz_min (c', x) ⟨hc', hxU⟩
      rw [dist_comm] at hxc'
      linarith
    · rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hcompl
      exact ⟨1, zero_lt_one, fun x _ ↦ hcompl ▸ mem_univ x⟩
  obtain ⟨r_jump, hr_jump, h_no_jump_thick⟩ := hr_jump_ex
  let K_rem : Set M := (X₀ : Set M) \ Metric.thickening (r_jump / 2) C_top
  have hK_rem_comp : IsCompact K_rem := X₀.isCompact.diff Metric.isOpen_thickening
  have hK_rem_lt : ∀ y ∈ K_rem, F y < b₁'' := by
    rintro y ⟨hyX₀, hy_not⟩
    by_contra hge
    push Not at hge
    exact hy_not (Metric.self_subset_thickening (half_pos hr_jump) _ (⟨hyX₀, hge⟩ : y ∈ C_top))
  have hb_gap₁ : 0 < b - b₁'' := by linarith
  have hb_gap₂ : 0 < b₁'' - a := by linarith
  obtain ⟨η_top, hη_top, hK_rem_bound⟩ :
      ∃ η > 0, η ≤ (b - b₁'') / 2 ∧ η ≤ (b₁'' - a) / 2 ∧ ∀ y ∈ K_rem, F y ≤ b₁'' - η := by
    by_cases hne : K_rem.Nonempty
    · obtain ⟨y₀, hy₀, hy₀_max⟩ := hK_rem_comp.exists_isMaxOn hne hF.continuousOn
      have hy₀_gap : 0 < b₁'' - F y₀ := by linarith [hK_rem_lt y₀ hy₀]
      refine ⟨min ((b₁'' - F y₀) / 2) (min ((b - b₁'') / 2) ((b₁'' - a) / 2)),
        by positivity,
        (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _), fun y hy ↦ ?_⟩
      have h1 : F y ≤ F y₀ := isMaxOn_iff.mp hy₀_max y hy
      have h2 : min ((b₁'' - F y₀) / 2) (min ((b - b₁'') / 2) ((b₁'' - a) / 2)) ≤
          (b₁'' - F y₀) / 2 := min_le_left _ _
      linarith [hK_rem_lt y₀ hy₀]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨min ((b - b₁'') / 2) ((b₁'' - a) / 2), by positivity, min_le_left _ _,
        min_le_right _ _, fun y hy ↦ (hne ▸ hy).elim⟩
  obtain ⟨δ_top, hδ_top, hF_uc_top⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hF) η_top hη_top
  -- Assemble ε > 0 satisfying all geometric and dynamical requirements.
  set ε := min (min (min δ_F (δ_top / 2)) (min (r_jump / 2) (dist u₁ u₂ / 2)))
    (min (min δ_f₁ (dist v₁ v₂ / 2)) (min δ_f₂ (dist w₁ w₂ / 2)))
  have hε : 0 < ε := by positivity
  have hε_δF : ε ≤ δ_F := by simp only [ε, min_le_iff]; exact Or.inl (Or.inl (Or.inl le_rfl))
  have hε_δtop : ε ≤ δ_top / 2 := by
    simp only [ε, min_le_iff]; exact Or.inl (Or.inl (Or.inr le_rfl))
  have hε_rjump : ε ≤ r_jump / 2 := by
    simp only [ε, min_le_iff]; exact Or.inl (Or.inr (Or.inl le_rfl))
  have hε_u : ε ≤ dist u₁ u₂ / 2 := by
    simp only [ε, min_le_iff]; exact Or.inl (Or.inr (Or.inr le_rfl))
  have hε_δf₁ : ε ≤ δ_f₁ := by
    simp only [ε, min_le_iff]; exact Or.inr (Or.inl (Or.inl le_rfl))
  have hε_v : ε ≤ dist v₁ v₂ / 2 := by
    simp only [ε, min_le_iff]; exact Or.inr (Or.inl (Or.inr le_rfl))
  have hε_δf₂ : ε ≤ δ_f₂ := by
    simp only [ε, min_le_iff]; exact Or.inr (Or.inr (Or.inl le_rfl))
  have hε_w : ε ≤ dist w₁ w₂ / 2 := by
    simp only [ε, min_le_iff]; exact Or.inr (Or.inr (Or.inr le_rfl))
  -- (P1) Disjointness of U_ε(D₁) and U_ε(D₂):
  have hU_disj : Disjoint (Metric.thickening ε D₁) (Metric.thickening ε D₂) := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨a₁_pt, ha₁_pt, hd₁⟩ := Metric.mem_thickening_iff.mp hx₁
    obtain ⟨a₂_pt, ha₂_pt, hd₂⟩ := Metric.mem_thickening_iff.mp hx₂
    have hle : dist u₁ u₂ ≤ dist a₁_pt a₂_pt :=
      isMinOn_iff.mp hu_min (a₁_pt, a₂_pt) ⟨ha₁_pt, ha₂_pt⟩
    have hd₁' : dist a₁_pt x < dist u₁ u₂ / 2 := by
      rw [dist_comm]; exact hd₁.trans_le hε_u
    have hd₂' : dist x a₂_pt < dist u₁ u₂ / 2 := hd₂.trans_le hε_u
    linarith [dist_triangle a₁_pt x a₂_pt]
  -- (P2) Eq. (6): x ∈ U_ε(X₀) ∩ {F ≥ b₁''} → F(f(x)) > a₁''.
  have h_no_jump : ∀ x ∈ Metric.thickening ε (X₀ : Set M), b₁'' ≤ F x → a₁'' < F (f x) := by
    intro x hx hxF
    obtain ⟨y, hyX₀, hxy⟩ := Metric.mem_thickening_iff.mp hx
    have hyC : y ∈ Metric.thickening (r_jump / 2) C_top := by
      by_contra hy_not
      have hFy : F y ≤ b₁'' - η_top := hK_rem_bound.2.2 y ⟨hyX₀, hy_not⟩
      have hxy_δ : dist x y < δ_top := by linarith
      have hFdiff : dist (F x) (F y) < η_top := hF_uc_top hxy_δ
      rw [Real.dist_eq] at hFdiff
      linarith [abs_lt.mp hFdiff]
    have hxC : x ∈ Metric.thickening r_jump C_top := by
      obtain ⟨c, hc, hyc⟩ := Metric.mem_thickening_iff.mp hyC
      have hxc : dist x c < r_jump := by
        calc dist x c ≤ dist x y + dist y c := dist_triangle _ _ _
          _ < ε + r_jump / 2 := add_lt_add hxy hyc
          _ ≤ r_jump / 2 + r_jump / 2 := add_le_add_left hε_rjump _
          _ = r_jump := add_halves r_jump
      exact Metric.mem_thickening_iff.mpr ⟨c, hc, hxc⟩
    exact h_no_jump_thick hxC
  -- (P3) Eq. (7): x ∈ U_ε(D₁) → f(x) ∉ U_ε(D₂) and vice versa.
  have h_stays₁ : ∀ x ∈ Metric.thickening ε D₁, f x ∉ Metric.thickening ε D₂ := by
    intro x hx hfx
    obtain ⟨a₁_pt, ha₁_pt, hd₁⟩ := Metric.mem_thickening_iff.mp hx
    obtain ⟨a₂_pt, ha₂_pt, hd₂⟩ := Metric.mem_thickening_iff.mp hfx
    have hd₁_δ : dist (f x) (f a₁_pt) < dist v₁ v₂ / 2 := hf_uc₁ (hd₁.trans_le hε_δf₁)
    have hd₂' : dist (f x) a₂_pt < dist v₁ v₂ / 2 := hd₂.trans_le hε_v
    have hle : dist v₁ v₂ ≤ dist (f a₁_pt) a₂_pt :=
      isMinOn_iff.mp hv_min (f a₁_pt, a₂_pt) ⟨mem_image_of_mem f ha₁_pt, ha₂_pt⟩
    rw [dist_comm] at hd₁_δ
    linarith [dist_triangle (f a₁_pt) (f x) a₂_pt]
  have h_stays₂ : ∀ x ∈ Metric.thickening ε D₂, f x ∉ Metric.thickening ε D₁ := by
    intro x hx hfx
    obtain ⟨a₂_pt, ha₂_pt, hd₂⟩ := Metric.mem_thickening_iff.mp hx
    obtain ⟨a₁_pt, ha₁_pt, hd₁⟩ := Metric.mem_thickening_iff.mp hfx
    have hd₂_δ : dist (f x) (f a₂_pt) < dist w₁ w₂ / 2 := hf_uc₂ (hd₂.trans_le hε_δf₂)
    have hd₁' : dist (f x) a₁_pt < dist w₁ w₂ / 2 := hd₁.trans_le hε_w
    have hle : dist w₁ w₂ ≤ dist (f a₂_pt) a₁_pt :=
      isMinOn_iff.mp hw_min (f a₂_pt, a₁_pt) ⟨mem_image_of_mem f ha₂_pt, ha₁_pt⟩
    rw [dist_comm] at hd₂_δ
    linarith [dist_triangle (f a₂_pt) (f x) a₁_pt]
  -- (P4) Partition of U_ε(X₀): {a_bot < F < b₁''} ⊆ U_ε(D₁) ∪ U_ε(D₂).
  have h_band_sub_D : ∀ x ∈ Metric.thickening ε (X₀ : Set M), a_bot < F x → F x < b₁'' →
      x ∈ Metric.thickening ε D₁ ∨ x ∈ Metric.thickening ε D₂ := by
    intro x hx _ _
    obtain ⟨y, hyX₀, hxy⟩ := Metric.mem_thickening_iff.mp hx
    have hxy_δ : dist x y < δ_F := hxy.trans_le hε_δF
    have habs := abs_lt.mp (by simpa [Real.dist_eq] using hF_uc hxy_δ)
    have hFy_lo : a_low ≤ F y := by
      have : η_F ≤ a_bot - a_low := (min_le_left _ _).trans (min_le_left _ _)
      linarith [habs.1, habs.2]
    have hFy_hi : F y ≤ b₁' := by
      have : η_F ≤ b₁' - b₁'' := (min_le_right _ _).trans (min_le_right _ _)
      linarith [habs.1, habs.2]
    rw [hX₀_coe] at hyX₀
    rcases hyX₀ with hyΓ₁ | hyΓ₂
    · exact Or.inl (Metric.mem_thickening_iff.mpr ⟨y, ⟨hyΓ₁, hFy_lo, hFy_hi⟩, hxy⟩)
    · exact Or.inr (Metric.mem_thickening_iff.mpr ⟨y, ⟨hyΓ₂, hFy_lo, hFy_hi⟩, hxy⟩)
  -- (P5) U_ε(A₁) and U_ε(A₂) lie strictly inside {a_bot < F < b₁''}.
  have hη₁_bd : η_F ≤ a₁''' - a_bot :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη₂_bd : η_F ≤ b₁'' - b₁''' := (min_le_right _ _).trans (min_le_left _ _)
  have hUA₁_band : ∀ x ∈ Metric.thickening ε A₁, a_bot < F x ∧ F x < b₁'' := fun _ hx ↦
    mem_band_of_mem_thickening_A (A := A₁) (fun _ h ↦ h.2) hε_δF hF_uc hη₁_bd hη₂_bd hx
  have hUA₂_band : ∀ x ∈ Metric.thickening ε A₂, a_bot < F x ∧ F x < b₁'' := fun _ hx ↦
    mem_band_of_mem_thickening_A (A := A₂) (fun _ h ↦ h.2) hε_δF hF_uc hη₁_bd hη₂_bd hx
  -- Suppose C(f) has two-sided shadowing; apply it to ε.
  intro hshad
  obtain ⟨δ, hδ, hshad_ε⟩ := hshad ε hε
  -- Step 3: construct δ-pseudo-orbit {X_n}_{n ∈ ℤ} in C(M).
  obtain ⟨T_back, hT_back⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp
      (tendsto_trajectoryBackwardTailSubcontinuum_nhds_full hγ₁ hγ₁_bot hγ₁_top)) δ hδ)
  obtain ⟨T_back2, hT_back2⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp
      (tendsto_trajectoryBackwardTailSubcontinuum_nhds_full hγ₂ hγ₂_bot hγ₂_top)) δ hδ)
  obtain ⟨T_fwd1, hT_fwd1⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp
      (tendsto_trajectoryForwardTailSubcontinuum_nhds_full hγ₁ hγ₁_bot hγ₁_top)) δ hδ)
  obtain ⟨T_fwd2, hT_fwd2⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp
      (tendsto_trajectoryForwardTailSubcontinuum_nhds_full hγ₂ hγ₂_bot hγ₂_top)) δ hδ)
  set T₀ := max (max (max T_back T_back2) (max T_fwd1 T_fwd2)) 0
  let Cf := TopologicalSpace.Subcontinuum.mapHomeomorph f
  have h_back_inter : ∀ r : ℝ,
      (((trajectoryBackwardTailSubcontinuum hγ₁ hγ₁_bot r : TopologicalSpace.Subcontinuum M) :
        Set M) ∩
        ((trajectoryBackwardTailSubcontinuum hγ₂ hγ₂_bot r : TopologicalSpace.Subcontinuum M) :
          Set M)).Nonempty := fun r ↦
    ⟨p, by rw [coe_trajectoryBackwardTailSubcontinuum]; exact mem_insert p _,
        by rw [coe_trajectoryBackwardTailSubcontinuum]; exact mem_insert p _⟩
  have h_fwd_inter : ∀ r : ℝ,
      (((trajectoryForwardTailSubcontinuum hγ₁ hγ₁_top r : TopologicalSpace.Subcontinuum M) :
        Set M) ∩
        ((trajectoryForwardTailSubcontinuum hγ₂ hγ₂_top r : TopologicalSpace.Subcontinuum M) :
          Set M)).Nonempty := fun r ↦
    ⟨q, by rw [coe_trajectoryForwardTailSubcontinuum]; exact mem_insert q _,
        by rw [coe_trajectoryForwardTailSubcontinuum]; exact mem_insert q _⟩
  let X_neg1 := subcontinuumUnion
    (trajectoryBackwardTailSubcontinuum hγ₁ hγ₁_bot T₀)
    (trajectoryBackwardTailSubcontinuum hγ₂ hγ₂_bot T₀) (h_back_inter T₀)
  have hX_neg1_coe : (X_neg1 : Set M) =
      (trajectoryBackwardTailSubcontinuum hγ₁ hγ₁_bot T₀ : Set M) ∪
        (trajectoryBackwardTailSubcontinuum hγ₂ hγ₂_bot T₀ : Set M) := by
    dsimp [X_neg1]; exact coe_subcontinuumUnion _ _ (h_back_inter T₀)
  let X_pos1 := subcontinuumUnion
    (trajectoryForwardTailSubcontinuum hγ₁ hγ₁_top (-T₀))
    (trajectoryForwardTailSubcontinuum hγ₂ hγ₂_top (-T₀)) (h_fwd_inter (-T₀))
  have hX_pos1_coe : (X_pos1 : Set M) =
      (trajectoryForwardTailSubcontinuum hγ₁ hγ₁_top (-T₀) : Set M) ∪
        (trajectoryForwardTailSubcontinuum hγ₂ hγ₂_top (-T₀) : Set M) := by
    dsimp [X_pos1]; exact coe_subcontinuumUnion _ _ (h_fwd_inter (-T₀))
  let ξ : ℤ → TopologicalSpace.Subcontinuum M := fun n ↦
    if n = 0 then X₀
    else if 0 < n then (Cf ^ (n - 1)) X_pos1
    else (Cf ^ (n + 1)) X_neg1
  have h_coe_Cf : ∀ A : TopologicalSpace.Subcontinuum M,
      ((Cf A : TopologicalSpace.Subcontinuum M) : Set M) = f '' (A : Set M) := fun _ ↦ rfl
  have hCf_X₀ : Cf X₀ = X₀ := by
    refine SetLike.coe_injective ?_
    ext x
    rw [h_coe_Cf, hX₀_coe, coe_trajectoryClosureSubcontinuum, coe_trajectoryClosureSubcontinuum]
    simp only [mem_image, mem_union, mem_range, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨y, (⟨t, rfl⟩ | rfl | rfl) | (⟨t, rfl⟩ | rfl | rfl), rfl⟩
      · exact Or.inl (Or.inl ⟨t + 1, (hγ₁_step t).symm⟩)
      · exact Or.inl (Or.inr (Or.inl hfp))
      · exact Or.inl (Or.inr (Or.inr hfq))
      · exact Or.inr (Or.inl ⟨t + 1, (hγ₂_step t).symm⟩)
      · exact Or.inr (Or.inr (Or.inl hfp))
      · exact Or.inr (Or.inr (Or.inr hfq))
    · rintro ((⟨t, rfl⟩ | hp | hq) | (⟨t, rfl⟩ | hp | hq))
      · exact ⟨γ₁ (t - 1), Or.inl (Or.inl ⟨t - 1, rfl⟩), by rw [hγ₁_step (t - 1), sub_add_cancel]⟩
      · exact ⟨p, Or.inl (Or.inr (Or.inl rfl)), hp ▸ hfp⟩
      · exact ⟨q, Or.inl (Or.inr (Or.inr rfl)), hq ▸ hfq⟩
      · exact ⟨γ₂ (t - 1), Or.inr (Or.inl ⟨t - 1, rfl⟩), by rw [hγ₂_step (t - 1), sub_add_cancel]⟩
      · exact ⟨p, Or.inr (Or.inr (Or.inl rfl)), hp ▸ hfp⟩
      · exact ⟨q, Or.inr (Or.inr (Or.inr rfl)), hq ▸ hfq⟩
  have hξ_po : Dynamics.IsTwoSidedPseudoOrbit Cf δ ξ := by
    refine ⟨hδ, fun n ↦ ?_⟩
    by_cases hn0 : n = 0
    · subst hn0
      have h1 : ξ 0 = X₀ := by simp [ξ]
      have h2 : ξ 1 = X_pos1 := by simp [ξ]
      rw [zero_add, h1, h2, hCf_X₀]
      have hle := dist_subcontinuumUnion_le_max
        Γ₁ Γ₂
        (trajectoryForwardTailSubcontinuum hγ₁ hγ₁_top (-T₀))
        (trajectoryForwardTailSubcontinuum hγ₂ hγ₂_top (-T₀))
        hp_inter (h_fwd_inter (-T₀))
      have hd1 : dist Γ₁ (trajectoryForwardTailSubcontinuum hγ₁ hγ₁_top (-T₀)) < δ := by
        rw [dist_comm]
        exact hT_fwd1 T₀ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
      have hd2 : dist Γ₂ (trajectoryForwardTailSubcontinuum hγ₂ hγ₂_top (-T₀)) < δ := by
        rw [dist_comm]
        exact hT_fwd2 T₀ ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
      exact hle.trans_lt (max_lt hd1 hd2)
    · by_cases hnm1 : n = -1
      · subst hnm1
        have h1 : ξ (-1) = X_neg1 := by simp [ξ]
        have h2 : ξ 0 = X₀ := by simp [ξ]
        rw [neg_add_cancel, h1, h2]
        have hCf_neg1 : Cf X_neg1 = subcontinuumUnion
            (trajectoryBackwardTailSubcontinuum hγ₁ hγ₁_bot (T₀ + 1))
            (trajectoryBackwardTailSubcontinuum hγ₂ hγ₂_bot (T₀ + 1))
            (h_back_inter (T₀ + 1)) := by
          refine SetLike.coe_injective ?_
          ext x
          rw [h_coe_Cf, hX_neg1_coe, coe_subcontinuumUnion,
            coe_trajectoryBackwardTailSubcontinuum, coe_trajectoryBackwardTailSubcontinuum,
            coe_trajectoryBackwardTailSubcontinuum, coe_trajectoryBackwardTailSubcontinuum]
          simp only [mem_image, mem_union, mem_insert_iff, mem_Iic]
          constructor
          · rintro ⟨y, (rfl | ⟨t, ht, rfl⟩) | (rfl | ⟨t, ht, rfl⟩), rfl⟩
            · exact Or.inl (Or.inl hfp)
            · exact Or.inl (Or.inr ⟨t + 1, by linarith, (hγ₁_step t).symm⟩)
            · exact Or.inr (Or.inl hfp)
            · exact Or.inr (Or.inr ⟨t + 1, by linarith, (hγ₂_step t).symm⟩)
          · rintro ((hp | ⟨t, ht, rfl⟩) | (hp | ⟨t, ht, rfl⟩))
            · exact ⟨p, Or.inl (Or.inl rfl), hp ▸ hfp⟩
            · exact ⟨γ₁ (t - 1), Or.inl (Or.inr ⟨t - 1, by linarith, rfl⟩),
                by rw [hγ₁_step (t - 1), sub_add_cancel]⟩
            · exact ⟨p, Or.inr (Or.inl rfl), hp ▸ hfp⟩
            · exact ⟨γ₂ (t - 1), Or.inr (Or.inr ⟨t - 1, by linarith, rfl⟩),
                by rw [hγ₂_step (t - 1), sub_add_cancel]⟩
        rw [hCf_neg1]
        have hle := dist_subcontinuumUnion_le_max
          (trajectoryBackwardTailSubcontinuum hγ₁ hγ₁_bot (T₀ + 1))
          (trajectoryBackwardTailSubcontinuum hγ₂ hγ₂_bot (T₀ + 1))
          Γ₁ Γ₂ (h_back_inter (T₀ + 1)) hp_inter
        have hTback_le : T_back ≤ T₀ :=
          (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
        have hTback2_le : T_back2 ≤ T₀ :=
          (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
        exact hle.trans_lt (max_lt
          (hT_back (T₀ + 1) (by linarith)) (hT_back2 (T₀ + 1) (by linarith)))
      · by_cases hpos : 0 < n
        · have hn1 : n + 1 ≠ 0 := by omega
          have hn1_pos : 0 < n + 1 := by omega
          simp only [ξ, hn0, hpos, hn1, hn1_pos, ↓reduceIte]
          rw [← Homeomorph.mul_apply, ← zpow_one_add,
            show (1 + (n - 1) : ℤ) = n + 1 - 1 by omega, dist_self]
          exact hδ
        · have hn1 : n + 1 ≠ 0 := by omega
          have hn1_not_pos : ¬ 0 < n + 1 := by omega
          simp only [ξ, hn0, hpos, hn1, hn1_not_pos, ↓reduceIte]
          rw [← Homeomorph.mul_apply, ← zpow_one_add,
            show (1 + (n + 1) : ℤ) = n + 1 + 1 by omega, dist_self]
          exact hδ
  obtain ⟨K, -, hK_shad⟩ := hshad_ε ξ hξ_po
  have hCf_zpow_X₀ : ∀ k : ℤ, (Cf ^ k) X₀ = X₀ := fun k ↦ by
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply, ih, hCf_X₀]
    | pred m ih =>
      rw [sub_eq_add_neg, add_comm (-(m : ℤ)) (-1), zpow_add, zpow_neg_one, Homeomorph.mul_apply,
        ih]
      exact (Equiv.symm_apply_eq _).mpr hCf_X₀.symm
  have hξ_sub_X₀ : ∀ n : ℤ, (ξ n : Set M) ⊆ (X₀ : Set M) := by
    intro n
    by_cases hn0 : n = 0
    · simp [ξ, hn0]
    · by_cases hpos : 0 < n
      · simp only [ξ, hn0, hpos, ↓reduceIte]
        rw [coe_subcontinuum_mapHomeomorph_zpow]
        rintro _ ⟨y, hy, rfl⟩
        rw [hX_pos1_coe, coe_trajectoryForwardTailSubcontinuum,
          coe_trajectoryForwardTailSubcontinuum] at hy
        have hyX₀ : y ∈ (X₀ : Set M) := by
          rw [hX₀_coe]
          rcases hy with (rfl | ⟨t, _, rfl⟩) | (rfl | ⟨t, _, rfl⟩)
          · exact Or.inl hq_mem_Γ₁
          · exact Or.inl (by rw [coe_trajectoryClosureSubcontinuum]; exact Or.inl ⟨t, rfl⟩)
          · exact Or.inr hq_mem_Γ₂
          · exact Or.inr (by rw [coe_trajectoryClosureSubcontinuum]; exact Or.inl ⟨t, rfl⟩)
        have hfk : (f ^ (n - 1)) '' (X₀ : Set M) = (X₀ : Set M) := by
          rw [← coe_subcontinuum_mapHomeomorph_zpow, hCf_zpow_X₀]
        exact hfk ▸ mem_image_of_mem _ hyX₀
      · simp only [ξ, hn0, hpos, ↓reduceIte]
        rw [coe_subcontinuum_mapHomeomorph_zpow]
        rintro _ ⟨y, hy, rfl⟩
        rw [hX_neg1_coe, coe_trajectoryBackwardTailSubcontinuum,
          coe_trajectoryBackwardTailSubcontinuum] at hy
        have hyX₀ : y ∈ (X₀ : Set M) := by
          rw [hX₀_coe]
          rcases hy with (rfl | ⟨t, _, rfl⟩) | (rfl | ⟨t, _, rfl⟩)
          · exact Or.inl hp_mem_Γ₁
          · exact Or.inl (by rw [coe_trajectoryClosureSubcontinuum]; exact Or.inl ⟨t, rfl⟩)
          · exact Or.inr hp_mem_Γ₂
          · exact Or.inr (by rw [coe_trajectoryClosureSubcontinuum]; exact Or.inl ⟨t, rfl⟩)
        have hfk : (f ^ (n + 1)) '' (X₀ : Set M) = (X₀ : Set M) := by
          rw [← coe_subcontinuum_mapHomeomorph_zpow, hCf_zpow_X₀]
        exact hfk ▸ mem_image_of_mem _ hyX₀
  -- Step 4a: as n → -∞, ξ n → {p}; choose n₀ ≥ 1 so K₀ := (Cf ^ (-n₀)) K ⊆ A.
  have hξ_neg_lim : ∀ m : ℕ, 1 ≤ m →
      ξ (-(m : ℤ)) = subcontinuumUnion
        (trajectoryBackwardTailSubcontinuum hγ₁ hγ₁_bot (T₀ - (m - 1 : ℕ)))
        (trajectoryBackwardTailSubcontinuum hγ₂ hγ₂_bot (T₀ - (m - 1 : ℕ)))
        (h_back_inter (T₀ - (m - 1 : ℕ))) := by
    intro m _
    have hne0 : -(m : ℤ) ≠ 0 := by omega
    have hnpos : ¬ 0 < -(m : ℤ) := by omega
    simp only [ξ, hne0, hnpos, ↓reduceIte]
    have hpow : ∀ k : ℕ, (Cf ^ (-(k : ℤ))) X_neg1 = subcontinuumUnion
        (trajectoryBackwardTailSubcontinuum hγ₁ hγ₁_bot (T₀ - k))
        (trajectoryBackwardTailSubcontinuum hγ₂ hγ₂_bot (T₀ - k))
        (h_back_inter (T₀ - k)) := by
      intro k
      induction k with
      | zero => simp [X_neg1]
      | succ k ih =>
        rw [Nat.cast_succ, neg_add, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_neg_one,
          Homeomorph.mul_apply, ih]
        have h_eq : subcontinuumUnion
            (trajectoryBackwardTailSubcontinuum hγ₁ hγ₁_bot (T₀ - k))
            (trajectoryBackwardTailSubcontinuum hγ₂ hγ₂_bot (T₀ - k))
            (h_back_inter (T₀ - k)) = Cf (subcontinuumUnion
              (trajectoryBackwardTailSubcontinuum hγ₁ hγ₁_bot (T₀ - ↑(k + 1)))
              (trajectoryBackwardTailSubcontinuum hγ₂ hγ₂_bot (T₀ - ↑(k + 1)))
              (h_back_inter (T₀ - ↑(k + 1)))) := by
          refine SetLike.coe_injective ?_
          ext x
          rw [h_coe_Cf, coe_subcontinuumUnion, coe_subcontinuumUnion,
            coe_trajectoryBackwardTailSubcontinuum, coe_trajectoryBackwardTailSubcontinuum,
            coe_trajectoryBackwardTailSubcontinuum, coe_trajectoryBackwardTailSubcontinuum]
          simp only [mem_image, mem_union, mem_insert_iff, mem_Iic]
          constructor
          · rintro ((hp | ⟨t, ht, rfl⟩) | (hp | ⟨t, ht, rfl⟩))
            · exact ⟨p, Or.inl (Or.inl rfl), hp ▸ hfp⟩
            · exact ⟨γ₁ (t - 1), Or.inl (Or.inr ⟨t - 1, by push_cast at ht ⊢; linarith, rfl⟩),
                by rw [hγ₁_step (t - 1), sub_add_cancel]⟩
            · exact ⟨p, Or.inr (Or.inl rfl), hp ▸ hfp⟩
            · exact ⟨γ₂ (t - 1), Or.inr (Or.inr ⟨t - 1, by push_cast at ht ⊢; linarith, rfl⟩),
                by rw [hγ₂_step (t - 1), sub_add_cancel]⟩
          · rintro ⟨y, (rfl | ⟨t, ht, rfl⟩) | (rfl | ⟨t, ht, rfl⟩), rfl⟩
            · exact Or.inl (Or.inl hfp)
            · exact Or.inl (Or.inr ⟨t + 1, by push_cast at ht ⊢; linarith, (hγ₁_step t).symm⟩)
            · exact Or.inr (Or.inl hfp)
            · exact Or.inr (Or.inr ⟨t + 1, by push_cast at ht ⊢; linarith, (hγ₂_step t).symm⟩)
        rw [h_eq]
        exact Cf.symm_apply_apply _
    rw [show -(m : ℤ) + 1 = -((m - 1 : ℕ) : ℤ) by omega]
    exact hpow (m - 1)
  have h_n0_ex : ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      dist (ξ (-(n₀ : ℤ))) (TopologicalSpace.Subcontinuum.singleton p) < ε := by
    obtain ⟨B₁, hB₁⟩ := Filter.eventually_atBot.mp ((Metric.tendsto_nhds.mp
      (tendsto_trajectoryBackwardTailSubcontinuum_nhds_singleton hγ₁ hγ₁_bot)) ε hε)
    obtain ⟨B₂, hB₂⟩ := Filter.eventually_atBot.mp ((Metric.tendsto_nhds.mp
      (tendsto_trajectoryBackwardTailSubcontinuum_nhds_singleton hγ₂ hγ₂_bot)) ε hε)
    obtain ⟨N, hN⟩ := exists_nat_ge (max (T₀ - B₁ + 2) (T₀ - B₂ + 2))
    refine ⟨N + 1, by omega, ?_⟩
    rw [hξ_neg_lim (N + 1) (by omega), Nat.add_sub_cancel]
    have hp_sing : (((TopologicalSpace.Subcontinuum.singleton p :
        TopologicalSpace.Subcontinuum M) : Set M) ∩
        (TopologicalSpace.Subcontinuum.singleton p : Set M)).Nonempty :=
      ⟨p, rfl, rfl⟩
    have hsing_eq : TopologicalSpace.Subcontinuum.singleton p =
        subcontinuumUnion (TopologicalSpace.Subcontinuum.singleton p)
          (TopologicalSpace.Subcontinuum.singleton p) hp_sing := by
      refine SetLike.coe_injective ?_
      ext x
      rw [coe_subcontinuumUnion, TopologicalSpace.Subcontinuum.coe_singleton, union_self]
    rw [hsing_eq]
    refine (dist_subcontinuumUnion_le_max _ _ _ _ _ _).trans_lt (max_lt ?_ ?_)
    · refine hB₁ _ ?_
      have : T₀ - B₁ + 2 ≤ N := (le_max_left _ _).trans hN
      linarith
    · refine hB₂ _ ?_
      have : T₀ - B₂ + 2 ≤ N := (le_max_right _ _).trans hN
      linarith
  obtain ⟨n₀, -, hn₀_dist⟩ := h_n0_ex
  let K₀ : TopologicalSpace.Subcontinuum M := (Cf ^ (-(n₀ : ℤ))) K
  have hK₀_in_A : ∀ x ∈ (K₀ : Set M), x ∈ Metric.thickening ε (X₀ : Set M) ∧ b₁'' ≤ F x := by
    intro x hx
    have hK₀_shad := (dist_subcontinuum_lt_iff.mp (hK_shad (-(n₀ : ℤ))))
    refine ⟨Metric.thickening_subset_of_subset ε (hξ_sub_X₀ (-(n₀ : ℤ))) (hK₀_shad.1 hx), ?_⟩
    have hdist_p : dist K₀ (TopologicalSpace.Subcontinuum.singleton p) < 2 * ε := by
      calc dist K₀ (TopologicalSpace.Subcontinuum.singleton p)
          ≤ dist K₀ (ξ (-(n₀ : ℤ))) +
            dist (ξ (-(n₀ : ℤ))) (TopologicalSpace.Subcontinuum.singleton p) := dist_triangle _ _ _
        _ < ε + ε := add_lt_add (hK_shad (-(n₀ : ℤ))) hn₀_dist
        _ = 2 * ε := (two_mul ε).symm
    have hxp : dist x p < 2 * ε := by
      have h1 := (dist_subcontinuum_lt_iff.mp hdist_p).1 hx
      rwa [TopologicalSpace.Subcontinuum.coe_singleton, Metric.thickening_singleton,
        Metric.mem_ball] at h1
    have hxp_δ : dist x p < δ_top := by linarith
    have habs : |F x - b| < η_top := by
      simpa [Real.dist_eq, b] using hF_uc_top hxp_δ
    rw [abs_lt] at habs
    have h2 : η_top ≤ (b - b₁'') / 2 := hK_rem_bound.1
    linarith
  -- Step 4b: as m → +∞, ξ m → {q}; for any x ∈ K₀, some iterate (f ^ k) x leaves A.
  have hξ_pos_lim : ∀ m : ℕ, 1 ≤ m →
      ξ (m : ℤ) = subcontinuumUnion
        (trajectoryForwardTailSubcontinuum hγ₁ hγ₁_top (-T₀ + (m - 1 : ℕ)))
        (trajectoryForwardTailSubcontinuum hγ₂ hγ₂_top (-T₀ + (m - 1 : ℕ)))
        (h_fwd_inter (-T₀ + (m - 1 : ℕ))) := by
    intro m _
    have hne0 : (m : ℤ) ≠ 0 := by omega
    have hpos : 0 < (m : ℤ) := by omega
    simp only [ξ, hne0, hpos, ↓reduceIte]
    have hpow : ∀ k : ℕ, (Cf ^ (k : ℤ)) X_pos1 = subcontinuumUnion
        (trajectoryForwardTailSubcontinuum hγ₁ hγ₁_top (-T₀ + k))
        (trajectoryForwardTailSubcontinuum hγ₂ hγ₂_top (-T₀ + k))
        (h_fwd_inter (-T₀ + k)) := by
      intro k
      induction k with
      | zero => simp [X_pos1]
      | succ k ih =>
        rw [Nat.cast_succ, add_comm (k : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply, ih]
        refine SetLike.coe_injective ?_
        ext x
        rw [h_coe_Cf, coe_subcontinuumUnion, coe_subcontinuumUnion,
          coe_trajectoryForwardTailSubcontinuum, coe_trajectoryForwardTailSubcontinuum,
          coe_trajectoryForwardTailSubcontinuum, coe_trajectoryForwardTailSubcontinuum]
        simp only [mem_image, mem_union, mem_insert_iff, mem_Ici]
        constructor
        · rintro ⟨y, (rfl | ⟨t, ht, rfl⟩) | (rfl | ⟨t, ht, rfl⟩), rfl⟩
          · exact Or.inl (Or.inl hfq)
          · exact Or.inl (Or.inr ⟨t + 1, by push_cast at ht ⊢; linarith, (hγ₁_step t).symm⟩)
          · exact Or.inr (Or.inl hfq)
          · exact Or.inr (Or.inr ⟨t + 1, by push_cast at ht ⊢; linarith, (hγ₂_step t).symm⟩)
        · rintro ((hq | ⟨t, ht, rfl⟩) | (hq | ⟨t, ht, rfl⟩))
          · exact ⟨q, Or.inl (Or.inl rfl), hq ▸ hfq⟩
          · exact ⟨γ₁ (t - 1), Or.inl (Or.inr ⟨t - 1, by push_cast at ht ⊢; linarith, rfl⟩),
              by rw [hγ₁_step (t - 1), sub_add_cancel]⟩
          · exact ⟨q, Or.inr (Or.inl rfl), hq ▸ hfq⟩
          · exact ⟨γ₂ (t - 1), Or.inr (Or.inr ⟨t - 1, by push_cast at ht ⊢; linarith, rfl⟩),
              by rw [hγ₂_step (t - 1), sub_add_cancel]⟩
    rw [show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega]
    exact hpow (m - 1)
  have h_m0_ex : ∃ m₀ : ℕ, 1 ≤ m₀ ∧
      dist (ξ (m₀ : ℤ)) (TopologicalSpace.Subcontinuum.singleton q) < ε := by
    obtain ⟨B₁, hB₁⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp
      (tendsto_trajectoryForwardTailSubcontinuum_nhds_singleton hγ₁ hγ₁_top)) ε hε)
    obtain ⟨B₂, hB₂⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp
      (tendsto_trajectoryForwardTailSubcontinuum_nhds_singleton hγ₂ hγ₂_top)) ε hε)
    obtain ⟨N, hN⟩ := exists_nat_ge (max (B₁ + T₀ + 2) (B₂ + T₀ + 2))
    refine ⟨N + 1, by omega, ?_⟩
    rw [hξ_pos_lim (N + 1) (by omega), Nat.add_sub_cancel]
    have hq_sing : (((TopologicalSpace.Subcontinuum.singleton q :
        TopologicalSpace.Subcontinuum M) : Set M) ∩
        (TopologicalSpace.Subcontinuum.singleton q : Set M)).Nonempty :=
      ⟨q, rfl, rfl⟩
    have hsing_eq : TopologicalSpace.Subcontinuum.singleton q =
        subcontinuumUnion (TopologicalSpace.Subcontinuum.singleton q)
          (TopologicalSpace.Subcontinuum.singleton q) hq_sing := by
      refine SetLike.coe_injective ?_
      ext x
      rw [coe_subcontinuumUnion, TopologicalSpace.Subcontinuum.coe_singleton, union_self]
    rw [hsing_eq]
    refine (dist_subcontinuumUnion_le_max _ _ _ _ _ _).trans_lt (max_lt ?_ ?_)
    · refine hB₁ _ ?_
      have : B₁ + T₀ + 2 ≤ N := (le_max_left _ _).trans hN
      linarith
    · refine hB₂ _ ?_
      have : B₂ + T₀ + 2 ≤ N := (le_max_right _ _).trans hN
      linarith
  obtain ⟨m₀, _, hm₀_dist⟩ := h_m0_ex
  have h_fk_mem_U : ∀ x ∈ (K₀ : Set M), ∀ k : ℕ,
      (f ^ k) x ∈ Metric.thickening ε (X₀ : Set M) := by
    intro x hx k
    rw [coe_subcontinuum_mapHomeomorph_zpow] at hx
    obtain ⟨y, hyK, rfl⟩ := hx
    have hfk : (f ^ k) ((f ^ (-(n₀ : ℤ))) y) = (f ^ ((k : ℤ) - (n₀ : ℤ))) y := by
      rw [← zpow_natCast, ← Homeomorph.mul_apply, ← zpow_add, sub_eq_add_neg]
    rw [hfk]
    have hmem_K : (f ^ ((k : ℤ) - (n₀ : ℤ))) y ∈
        (((Cf ^ ((k : ℤ) - (n₀ : ℤ))) K : TopologicalSpace.Subcontinuum M) : Set M) := by
      rw [coe_subcontinuum_mapHomeomorph_zpow]
      exact mem_image_of_mem _ hyK
    have hshad_k := (dist_subcontinuum_lt_iff.mp (hK_shad ((k : ℤ) - (n₀ : ℤ)))).1 hmem_K
    exact Metric.thickening_subset_of_subset ε (hξ_sub_X₀ _) hshad_k
  have h_exit_A : ∀ x ∈ (K₀ : Set M), ∃ k : ℕ, 1 ≤ k ∧ ¬ (b₁'' ≤ F ((f ^ k) x)) := by
    intro x hx
    refine ⟨n₀ + m₀, by omega, ?_⟩
    rw [coe_subcontinuum_mapHomeomorph_zpow] at hx
    obtain ⟨y, hyK, rfl⟩ := hx
    have hfk : (f ^ (n₀ + m₀)) ((f ^ (-(n₀ : ℤ))) y) = (f ^ (m₀ : ℤ)) y := by
      rw [← zpow_natCast, ← Homeomorph.mul_apply, ← zpow_add,
        show ((n₀ + m₀ : ℕ) : ℤ) + -(n₀ : ℤ) = (m₀ : ℤ) by omega]
    rw [hfk]
    have hmem_K : (f ^ (m₀ : ℤ)) y ∈
        (((Cf ^ (m₀ : ℤ)) K : TopologicalSpace.Subcontinuum M) : Set M) := by
      rw [coe_subcontinuum_mapHomeomorph_zpow]
      exact mem_image_of_mem _ hyK
    have hdist_q :
        dist ((Cf ^ (m₀ : ℤ)) K) (TopologicalSpace.Subcontinuum.singleton q) < 2 * ε := by
      calc dist ((Cf ^ (m₀ : ℤ)) K) (TopologicalSpace.Subcontinuum.singleton q)
          ≤ dist ((Cf ^ (m₀ : ℤ)) K) (ξ (m₀ : ℤ)) +
            dist (ξ (m₀ : ℤ)) (TopologicalSpace.Subcontinuum.singleton q) := dist_triangle _ _ _
        _ < ε + ε := add_lt_add (hK_shad (m₀ : ℤ)) hm₀_dist
        _ = 2 * ε := (two_mul ε).symm
    have hzq : dist ((f ^ (m₀ : ℤ)) y) q < 2 * ε := by
      have h1 := (dist_subcontinuum_lt_iff.mp hdist_q).1 hmem_K
      rwa [TopologicalSpace.Subcontinuum.coe_singleton, Metric.thickening_singleton,
        Metric.mem_ball] at h1
    have hzq_δ : dist ((f ^ (m₀ : ℤ)) y) q < δ_top := by linarith
    have habs : |F ((f ^ (m₀ : ℤ)) y) - a| < η_top := by
      simpa [Real.dist_eq, a] using hF_uc_top hzq_δ
    rw [abs_lt] at habs
    have h2 : η_top ≤ (b₁'' - a) / 2 := hK_rem_bound.2.1
    linarith
  -- Step 4c: first exit time k_exit and dichotomy U_ε(D₁) vs U_ε(D₂).
  let k_exit : ∀ x ∈ (K₀ : Set M), ℕ := fun x hx ↦ Nat.find (h_exit_A x hx)
  have hk_exit_pos : ∀ x (hx : x ∈ (K₀ : Set M)), 1 ≤ k_exit x hx := fun x hx ↦
    (Nat.find_spec (h_exit_A x hx)).1
  have hk_exit_lt : ∀ x (hx : x ∈ (K₀ : Set M)), F ((f ^ (k_exit x hx)) x) < b₁'' := fun x hx ↦
    not_le.mp (Nat.find_spec (h_exit_A x hx)).2
  have hk_exit_min : ∀ x (hx : x ∈ (K₀ : Set M)), ∀ j < k_exit x hx, b₁'' ≤ F ((f ^ j) x) := by
    intro x hx j hj
    by_cases hj0 : j = 0
    · subst hj0; simpa using (hK₀_in_A x hx).2
    · exact not_not.mp (not_and.mp (Nat.find_min (h_exit_A x hx) hj) (by omega))
  have hk_exit_gt_abot : ∀ x (hx : x ∈ (K₀ : Set M)), a_bot < F ((f ^ (k_exit x hx)) x) := by
    intro x hx
    let k := k_exit x hx
    have hk1 : 1 ≤ k := hk_exit_pos x hx
    have hpred_mem : (f ^ (k - 1)) x ∈ Metric.thickening ε (X₀ : Set M) :=
      h_fk_mem_U x hx (k - 1)
    have hpred_ge : b₁'' ≤ F ((f ^ (k - 1)) x) := hk_exit_min x hx (k - 1) (by omega)
    have hk_lo : a₁'' < F ((f ^ k) x) := by
      have heq : (f ^ k) x = f ((f ^ (k - 1)) x) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ', Homeomorph.mul_apply]
      rw [heq]
      exact h_no_jump _ hpred_mem hpred_ge
    exact habot_lt_a₁'''.trans (ha₁'''_lt_a₁''.trans hk_lo)
  have hk_exit_hit : ∀ x (hx : x ∈ (K₀ : Set M)),
      (f ^ (k_exit x hx)) x ∈ Metric.thickening ε D₁ ∨
        (f ^ (k_exit x hx)) x ∈ Metric.thickening ε D₂ := fun x hx ↦
    h_band_sub_D _ (h_fk_mem_U x hx (k_exit x hx)) (hk_exit_gt_abot x hx) (hk_exit_lt x hx)
  have h_stay_D₁ : ∀ x ∈ (K₀ : Set M), ∀ k : ℕ,
      (f ^ k) x ∈ Metric.thickening ε D₁ → F ((f ^ k) x) < b₁'' →
        ∀ m ≥ k, a_bot < F ((f ^ m) x) → (f ^ m) x ∈ Metric.thickening ε D₁ :=
    fun x hx k hkD hklt m hm hgt ↦
      stay_in_band_D f hF_anti h_stays₁ h_band_sub_D (h_fk_mem_U x hx) hkD hklt hm hgt
  have h_stay_D₂ : ∀ x ∈ (K₀ : Set M), ∀ k : ℕ,
      (f ^ k) x ∈ Metric.thickening ε D₂ → F ((f ^ k) x) < b₁'' →
        ∀ m ≥ k, a_bot < F ((f ^ m) x) → (f ^ m) x ∈ Metric.thickening ε D₂ :=
    fun x hx k hkD hklt m hm hgt ↦
      stay_in_band_D f hF_anti h_stays₂
        (fun y hy ha hb ↦ (h_band_sub_D y hy ha hb).symm) (h_fk_mem_U x hx) hkD hklt hm hgt
  -- Step 4d: locally constant Bool-valued map φ on connected K₀.
  let φ : {x : M // x ∈ (K₀ : Set M)} → Bool := fun x ↦
    decide ((f ^ (k_exit x.1 x.2)) x.1 ∈ Metric.thickening ε D₁)
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro x₀
    let k₀ := k_exit x₀.1 x₀.2
    have hk₀_gt : a_bot < F ((f ^ k₀) x₀.1) := hk_exit_gt_abot x₀.1 x₀.2
    have hk₀_lt : F ((f ^ k₀) x₀.1) < b₁'' := hk_exit_lt x₀.1 x₀.2
    have hFk_cont : Continuous (fun y : {x : M // x ∈ (K₀ : Set M)} ↦ F ((f ^ k₀) y.1)) :=
      hF.comp ((f ^ k₀).continuous.comp continuous_subtype_val)
    rcases hk_exit_hit x₀.1 x₀.2 with hk₀_D₁ | hk₀_D₂
    · have hopen : IsOpen {y : {x : M // x ∈ (K₀ : Set M)} |
          (f ^ k₀) y.1 ∈ Metric.thickening ε D₁ ∧
            a_bot < F ((f ^ k₀) y.1) ∧ F ((f ^ k₀) y.1) < b₁''} :=
        (Metric.isOpen_thickening.preimage
          ((f ^ k₀).continuous.comp continuous_subtype_val)).inter
          (((isOpen_lt' a_bot).preimage hFk_cont).inter ((isOpen_gt' b₁'').preimage hFk_cont))
      refine ContinuousAt.congr (f := fun _ ↦ true) continuousAt_const ?_
      filter_upwards [hopen.mem_nhds ⟨hk₀_D₁, hk₀_gt, hk₀_lt⟩] with y ⟨hy, hy_gt, _⟩
      simp only [φ]
      let ky := k_exit y.1 y.2
      have hky_le : ky ≤ k₀ := by
        by_contra hgt
        push Not at hgt
        linarith [hk_exit_min y.1 y.2 k₀ hgt]
      rcases hk_exit_hit y.1 y.2 with hky_D₁ | hky_D₂
      · exact (decide_eq_true hky_D₁).symm
      · have hk₀_D₂ := h_stay_D₂ y.1 y.2 ky hky_D₂ (hk_exit_lt y.1 y.2) k₀ hky_le hy_gt
        exact (Set.disjoint_left.mp hU_disj hy hk₀_D₂).elim
    · have hopen : IsOpen {y : {x : M // x ∈ (K₀ : Set M)} |
          (f ^ k₀) y.1 ∈ Metric.thickening ε D₂ ∧
            a_bot < F ((f ^ k₀) y.1) ∧ F ((f ^ k₀) y.1) < b₁''} :=
        (Metric.isOpen_thickening.preimage
          ((f ^ k₀).continuous.comp continuous_subtype_val)).inter
          (((isOpen_lt' a_bot).preimage hFk_cont).inter ((isOpen_gt' b₁'').preimage hFk_cont))
      refine ContinuousAt.congr (f := fun _ ↦ false) continuousAt_const ?_
      filter_upwards [hopen.mem_nhds ⟨hk₀_D₂, hk₀_gt, hk₀_lt⟩] with y ⟨hy, hy_gt, _⟩
      simp only [φ]
      rw [eq_comm, decide_eq_false_iff_not]
      let ky := k_exit y.1 y.2
      have hky_le : ky ≤ k₀ := by
        by_contra hgt
        push Not at hgt
        linarith [hk_exit_min y.1 y.2 k₀ hgt]
      rcases hk_exit_hit y.1 y.2 with hky_D₁ | hky_D₂
      · have hk₀_D₁ := h_stay_D₁ y.1 y.2 ky hky_D₁ (hk_exit_lt y.1 y.2) k₀ hky_le hy_gt
        exact (Set.disjoint_left.mp hU_disj hk₀_D₁ hy).elim
      · intro hD₁
        exact Set.disjoint_left.mp hU_disj hD₁ hky_D₂
  obtain ⟨x_base, hx_base⟩ := K₀.nonempty
  have hφ_const : ∀ x : {x : M // x ∈ (K₀ : Set M)}, φ x = φ ⟨x_base, hx_base⟩ := by
    have : ConnectedSpace {x : M // x ∈ (K₀ : Set M)} := Subtype.connectedSpace K₀.isConnected
    let S : Set {x : M // x ∈ (K₀ : Set M)} := {x | φ x = φ ⟨x_base, hx_base⟩}
    have hS_clopen : IsClopen S :=
      ⟨isClosed_singleton.preimage hφ_cont,
        (isOpen_discrete ({φ ⟨x_base, hx_base⟩} : Set Bool)).preimage hφ_cont⟩
    have hS_univ : S = univ := hS_clopen.eq_univ ⟨⟨x_base, hx_base⟩, rfl⟩
    intro x
    exact (Set.ext_iff.mp hS_univ x).mpr (mem_univ x)
  have hK₀_to_K : (f ^ n₀) '' (K₀ : Set M) = (K : Set M) := by
    have heq : (Cf ^ (n₀ : ℤ)) K₀ = K := by
      dsimp [K₀]
      rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply]
    have hcoe := congrArg (SetLike.coe : TopologicalSpace.Subcontinuum M → Set M) heq
    rw [coe_subcontinuum_mapHomeomorph_zpow, zpow_natCast] at hcoe
    exact hcoe
  have hK_shad0 := (dist_subcontinuum_lt_iff.mp (by simpa [ξ] using hK_shad 0)).2
  rcases hbase : φ ⟨x_base, hx_base⟩
  · -- Case φ ≡ false: K is disjoint from U_ε(A₁), contradicting dist K X₀ < ε.
    have ⟨z₁, hz₁_A₁⟩ := hA₁_ne
    have hz₁_X₀ : z₁ ∈ (X₀ : Set M) := by
      rw [hX₀_coe]; exact Or.inl hz₁_A₁.1
    obtain ⟨y₁, hy₁K, hy₁z₁⟩ := Metric.mem_thickening_iff.mp (hK_shad0 hz₁_X₀)
    rw [← hK₀_to_K] at hy₁K
    obtain ⟨x₁, hx₁K₀, rfl⟩ := hy₁K
    have hφ_x₁ : φ ⟨x₁, hx₁K₀⟩ = false := (hφ_const ⟨x₁, hx₁K₀⟩).trans hbase
    set k₁ := k_exit x₁ hx₁K₀
    have hk₁_D₂ : (f ^ k₁) x₁ ∈ Metric.thickening ε D₂ :=
      (hk_exit_hit x₁ hx₁K₀).resolve_left (by simpa [φ, k₁] using hφ_x₁)
    have hfn₀_not_A₁ : (f ^ n₀) x₁ ∉ Metric.thickening ε A₁ := by
      rcases lt_or_ge n₀ k₁ with hlt | hge
      · intro hmem
        have := (hUA₁_band _ hmem).2
        linarith [hk_exit_min x₁ hx₁K₀ n₀ hlt]
      · intro hmem
        have hn₀_D₂ := h_stay_D₂ x₁ hx₁K₀ k₁ hk₁_D₂
          (hk_exit_lt x₁ hx₁K₀) n₀ hge (hUA₁_band _ hmem).1
        exact Set.disjoint_left.mp hU_disj
          (Metric.thickening_subset_of_subset ε hA₁_sub_D₁ hmem) hn₀_D₂
    rw [dist_comm] at hy₁z₁
    exact hfn₀_not_A₁ (Metric.mem_thickening_iff.mpr ⟨z₁, hz₁_A₁, hy₁z₁⟩)
  · -- Case φ ≡ true: K is disjoint from U_ε(A₂), contradicting dist K X₀ < ε.
    have ⟨z₂, hz₂_A₂⟩ := hA₂_ne
    have hz₂_X₀ : z₂ ∈ (X₀ : Set M) := by
      rw [hX₀_coe]; exact Or.inr hz₂_A₂.1
    obtain ⟨y₂, hy₂K, hy₂z₂⟩ := Metric.mem_thickening_iff.mp (hK_shad0 hz₂_X₀)
    rw [← hK₀_to_K] at hy₂K
    obtain ⟨x₂, hx₂K₀, rfl⟩ := hy₂K
    have hφ_x₂ : φ ⟨x₂, hx₂K₀⟩ = true := (hφ_const ⟨x₂, hx₂K₀⟩).trans hbase
    set k₂ := k_exit x₂ hx₂K₀
    have hk₂_D₁ : (f ^ k₂) x₂ ∈ Metric.thickening ε D₁ := by
      simpa [φ, k₂] using hφ_x₂
    have hfn₀_not_A₂ : (f ^ n₀) x₂ ∉ Metric.thickening ε A₂ := by
      rcases lt_or_ge n₀ k₂ with hlt | hge
      · intro hmem
        have := (hUA₂_band _ hmem).2
        linarith [hk_exit_min x₂ hx₂K₀ n₀ hlt]
      · intro hmem
        have hn₀_D₁ := h_stay_D₁ x₂ hx₂K₀ k₂ hk₂_D₁
          (hk_exit_lt x₂ hx₂K₀) n₀ hge (hUA₂_band _ hmem).1
        exact Set.disjoint_left.mp hU_disj hn₀_D₁
          (Metric.thickening_subset_of_subset ε hA₂_sub_D₂ hmem)
    rw [dist_comm] at hy₂z₂
    exact hfn₀_not_A₂ (Metric.mem_thickening_iff.mpr ⟨z₂, hz₂_A₂, hy₂z₂⟩)

end NonShadowing

end Papers.arxiv_2503_09745

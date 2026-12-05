module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Rego, C. Rojas, X. Wen, "Rescaled
   topological entropy", arXiv:2506.02383, https://arxiv.org/abs/2506.02383v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02383.TopologicalEntropyProps

/-!
# Periodic Orbit Growth Bounds Under Rescaling and $k^*$-Expansivity

Establishes the upper bound `\eqref{precatorinho}` on the exponential growth rate of primitive
periodic orbits in terms of the rescaled topological entropy `e^*(X)` for rescaling expansive and
$k^*$-expansive $C^1$ vector fields on closed Riemannian manifolds with dynamically isolated
singular set.

## Main declarations

- `Papers.arxiv_2506_02383.exists_pos_forall_closedOrbit_inter_levelSet`: dynamic isolation of
  `Sing(X)` implies that all closed orbits intersect a uniform positive superlevel set `M_δ`.
- `Papers.arxiv_2506_02383.exists_periodicOrbitCountBetween_le_rescaledSepMaxcardOn`,
  `Papers.arxiv_2506_02383.exists_periodicOrbitCountBetween_le_of_isKStarExpansive`: the
  windowed periodic-orbit separation inequality `v_{α/2}(t) ≤ S^*(t, α, M_δ)` (`\eqref{poro}`).
- `Papers.arxiv_2506_02383.periodicOrbitCount_lt_top`,
  `Papers.arxiv_2506_02383.periodicOrbitCount_lt_top_of_isKStarExpansive`: finiteness of `v(t)`
  for every horizon `t : ℝ`.
- `Papers.arxiv_2506_02383.periodicOrbitCount_limsup_le_rescaledTopEntropy`,
  `Papers.arxiv_2506_02383.periodicOrbitCount_toReal_limsup_le_rescaledTopEntropy`: Main Theorem
  Item (6) (`\eqref{precatorinho}`) in `EReal` and `ℝ`.
- `Papers.arxiv_2506_02383.periodicOrbitCount_limsup_le_rescaledTopEntropy_of_isKStarExpansive`,
  `Papers.arxiv_2506_02383.periodicOrbitCount_toReal_limsup_le_of_isKStarExpansive`: Corollary 1
  (`\eqref{precatorinho}` for $k^*$-expansive vector fields) in `EReal` and `ℝ`.

## Source correspondence

Corresponds to `Rescaled_topological_entropy_arXiv1.tex`
(`arXiv:2506.02383v1`), Section 1 (Main Theorem Item (6), `\eqref{precatorinho}`, and Corollary 1,
lines 234–259) and Section 4 (proof of Item (6), `\eqref{poro}`, lines 1086–1145). On closed orbits
of periods `a, b ∈ [t - α/2, t + α/2]`, the linear homeomorphism `h(s) = (b / a) * s` directly
realizes the reparametrization invoked from `\cite{wy}` (Theorem 1.1-(v)).

## Formalization Notes

- Lines 1130–1136 (proof of Item (6)): summing `v_{α/2}(n α)` up to `⌊t / α⌋` misses periods in
  `(⌊t / α⌋ α + α / 2, t]` when `t - ⌊t / α⌋ α > α / 2`; repaired by summing up to `⌈t / α⌉` and
  bounding `S^*(n α, α, M_δ) ≤ S^*(t + α, α, M_δ)` via time monotonicity, which yields the same
  asymptotic upper bound `e^*(X)`.
-/

public section

namespace Papers.arxiv_2506_02383

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

section PeriodicOrbitBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [CompactSpace M]

omit [IsRiemannianManifold I M] in
/-- If `Sing(X)` is dynamically isolated, there exists `δ > 0` such that every closed orbit of
`flowOfVecField X hv` intersects the norm superlevel set `levelSet X δ` (lines 1087–1089). -/
theorem exists_pos_forall_closedOrbit_inter_levelSet (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hiso : IsDynamicallyIsolatedSing X hv) :
    ∃ δ > 0, ∀ γ : Flow.ClosedOrbit (flowOfVecField X hv),
      ∃ x ∈ γ.support, x ∈ levelSet X δ := by
  let φ := flowOfVecField X hv
  obtain ⟨U, hU_open, hsing_sub, hU_max⟩ := isDynamicallyIsolatedSing_iff.mp hiso
  have hUc_comp : IsCompact Uᶜ := hU_open.isClosed_compl.isCompact
  have hUc_reg : Uᶜ ⊆ regSet X := by
    rw [regSet_eq_compl_singSet]
    exact compl_subset_compl.mpr hsing_sub
  obtain ⟨δ, hδ_pos, hUc_sub⟩ := exists_pos_forall_lt_levelSet_of_isCompact hv hUc_comp hUc_reg
  refine ⟨δ, hδ_pos, fun γ ↦ ?_⟩
  induction γ using Flow.ClosedOrbit.ind with
  | h p =>
    rw [Flow.ClosedOrbit.support_mk]
    by_contra hno
    push Not at hno
    have hinU : ∀ t : ℝ, φ t p.point ∈ U := by
      intro t
      by_contra hnotU
      have hmem_orb : φ t p.point ∈ Flow.orbit φ p.point := Flow.mem_orbit φ p.point t
      exact absurd (hUc_sub δ le_rfl hnotU) (hno (φ t p.point) hmem_orb)
    have hsing : p.point ∈ singSet X := hU_max p.point hinU
    rw [mem_singSet_iff, ← flowOfVecField_eq_self_iff X hv] at hsing
    obtain ⟨t₀, ht₀⟩ := p.exists_apply_ne
    exact ht₀ (hsing t₀)

omit [CompactSpace M] in
private lemma closedOrbit_properties_of_mem_support {φ : Flow ℝ M} {γ : Flow.ClosedOrbit φ}
    {x : M} (hx : x ∈ γ.support) :
    φ γ.period x = x ∧ Flow.orbit φ x = γ.support ∧ φ.minimalPeriod x = γ.minimalPeriod := by
  induction γ using Flow.ClosedOrbit.ind with
  | h p =>
    rw [Flow.ClosedOrbit.support_mk] at hx ⊢
    rw [Flow.ClosedOrbit.period_mk, Flow.ClosedOrbit.minimalPeriod_mk]
    obtain ⟨s, rfl⟩ := (Flow.mem_orbit_iff φ).mp hx
    refine ⟨?_, φ.orbit_apply s p.point, φ.minimalPeriod_apply s p.point⟩
    rw [φ.apply_comm, p.apply_period]

omit [CompactSpace M] in
private lemma eq_of_isPrimitive_of_mem_orbit {φ : Flow ℝ M} {γ₁ γ₂ : Flow.ClosedOrbit φ}
    (hγ₁ : γ₁.IsPrimitive) (hγ₂ : γ₂.IsPrimitive) {x y : M}
    (hx : x ∈ γ₁.support) (hy : y ∈ γ₂.support) (horb : y ∈ Flow.orbit φ x) :
    γ₁ = γ₂ := by
  obtain ⟨_, horb_x, hmin_x⟩ := closedOrbit_properties_of_mem_support hx
  obtain ⟨_, horb_y, hmin_y⟩ := closedOrbit_properties_of_mem_support hy
  obtain ⟨τ, rfl⟩ := (Flow.mem_orbit_iff φ).mp horb
  have hsup : γ₁.support = γ₂.support := by
    rw [← horb_x, ← horb_y, φ.orbit_apply]
  have hper : γ₁.period = γ₂.period := by
    rw [Flow.ClosedOrbit.isPrimitive_iff.mp hγ₁, Flow.ClosedOrbit.isPrimitive_iff.mp hγ₂,
      ← hmin_x, ← hmin_y, φ.minimalPeriod_apply]
  exact Flow.ClosedOrbit.ext hsup hper

private def linearScaleHomeomorph {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ℝ ≃ₜ ℝ where
  toFun s := (b / a) * s
  invFun u := (a / b) * u
  left_inv s := by field_simp [ha.ne', hb.ne']
  right_inv u := by field_simp [ha.ne', hb.ne']
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

private lemma strictMono_linearScaleHomeomorph {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMono (linearScaleHomeomorph ha hb) := fun _ _ hlt ↦
  mul_lt_mul_of_pos_left hlt (div_pos hb ha)

private lemma linearScaleHomeomorph_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    linearScaleHomeomorph ha hb 0 = 0 :=
  mul_zero (b / a)

omit [CompactSpace M] in
private lemma flow_eq_sub_int_mul {φ : Flow ℝ M} {x : M} {a : ℝ} (ha : φ a x = x)
    (k : ℤ) (s : ℝ) : φ s x = φ (s - (k : ℝ) * a) x := by
  have hk_per : (k : ℝ) * a ∈ φ.periods x := by
    rw [← zsmul_eq_mul]
    exact zsmul_mem (φ.mem_periods.mpr ha) k
  have hk_fix : φ ((k : ℝ) * a) x = x := φ.mem_periods.mp hk_per
  calc φ s x = φ ((s - (k : ℝ) * a) + (k : ℝ) * a) x := by rw [sub_add_cancel]
    _ = φ (s - (k : ℝ) * a) (φ ((k : ℝ) * a) x) := φ.map_add _ _ _
    _ = φ (s - (k : ℝ) * a) x := by rw [hk_fix]

/-- Reparametrized whole-line orbit closeness on closed orbits of nearby periods: if `φ a x = x`
and `φ b y = y` with `a, b ∈ [t - α/2, t + α/2]` and `rescaledBowenDist X φ t x y < α`, then
`h(s) = (b / a) * s` keeps `φ (h s) y` within `(K_sep * α) * ‖X (φ s x)‖` of `φ s x` for all
`s : ℝ`. -/
private lemma exists_closedOrbit_reparam_dist_bound (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ∃ (r_sep K_sep : ℝ), 0 < r_sep ∧ 0 < K_sep ∧
      ∀ {α t a b : ℝ}, 0 < α → α ≤ r_sep → 0 ≤ t →
        ∀ (ha : 0 < a) (hb : 0 < b),
        a ∈ Icc (t - α / 2) (t + α / 2) → b ∈ Icc (t - α / 2) (t + α / 2) →
        ∀ {x y : M}, x ∈ regSet X →
          flowOfVecField X hv a x = x → flowOfVecField X hv b y = y →
          rescaledBowenDist X (flowOfVecField X hv) t x y < α →
          ∀ s : ℝ,
            dist (flowOfVecField X hv s x)
              (flowOfVecField X hv (linearScaleHomeomorph ha hb s) y) ≤
              (K_sep * α) * ‖X (flowOfVecField X hv s x)‖ := by
  let φ := flowOfVecField X hv
  obtain ⟨r_w, hr_w, hwendy⟩ := exists_radius_norm_vecField_between X hv
  obtain ⟨C_cope, L_cope, hC_cope, hL_cope, hcope⟩ := exists_exp_norm_flowOfVecField_bounds X hv
  obtain ⟨τ_disp, _, C_high, hτ_disp, _, hC_high, hdisp⟩ :=
    exists_local_displacement_bounds_flowOfVecField X hv
  set r_sep := min 2 (min r_w ((2 / 3 : ℝ) * τ_disp))
  have hr_sep : 0 < r_sep := lt_min zero_lt_two (lt_min hr_w (by positivity))
  set K_sep := (1 + 4 * C_high) * C_cope * Real.exp L_cope
  have hK_sep : 0 < K_sep := by
    have : 0 < C_cope := zero_lt_one.trans_le hC_cope
    positivity
  refine ⟨r_sep, K_sep, hr_sep, hK_sep,
    fun {α t a b} hα hα_le ht ha hb ha_mem hb_mem {x y} hx_reg hxa hyb hbowen s ↦ ?_⟩
  have hα_2 : α ≤ 2 := hα_le.trans (min_le_left _ _)
  have hα_rw : α ≤ r_w := hα_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα_τ : (3 / 2 : ℝ) * α ≤ τ_disp := by
    have h := hα_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  set k : ℤ := Int.floor (s / a)
  set r : ℝ := s - (k : ℝ) * a
  have hr_nonneg : 0 ≤ r := by
    have hk_le : (k : ℝ) * a ≤ s := (le_div_iff₀ ha).mp (Int.floor_le (s / a))
    dsimp only [r]; linarith
  have hr_lt_a : r < a := by
    have hs_lt : s < ((k : ℝ) + 1) * a := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one (s / a))
    dsimp only [r]; linarith
  have hφsx : φ s x = φ r x := flow_eq_sub_int_mul hxa k s
  have hhs_sub : linearScaleHomeomorph ha hb s - (k : ℝ) * b = (b / a) * r := by
    change (b / a) * s - (k : ℝ) * b = (b / a) * (s - (k : ℝ) * a)
    have hmul : (b / a) * ((k : ℝ) * a) = (k : ℝ) * b := by
      calc (b / a) * ((k : ℝ) * a) = (k : ℝ) * ((b / a) * a) := by ring
        _ = (k : ℝ) * b := by rw [div_mul_cancel₀ b ha.ne']
    linarith
  have hφhsy : φ (linearScaleHomeomorph ha hb s) y = φ ((b / a) * r) y := by
    rw [flow_eq_sub_int_mul hyb k (linearScaleHomeomorph ha hb s), hhs_sub]
  set r' : ℝ := min r t
  have hr'_mem : r' ∈ Icc (0 : ℝ) (max t 0) :=
    ⟨le_min hr_nonneg ht, (min_le_right r t).trans (le_max_left t 0)⟩
  have hr_sub_r' : |r - r'| ≤ α / 2 := by
    have hge0 : 0 ≤ r - r' := sub_nonneg.mpr (min_le_left r t)
    rw [abs_of_nonneg hge0]
    dsimp only [r']
    rcases le_or_gt r t with hrt | htr
    · rw [min_eq_left hrt, sub_self]; positivity
    · rw [min_eq_right htr.le]
      linarith [hr_lt_a, ha_mem.2]
  have hba_diff : |b - a| ≤ α := by
    rw [abs_le]
    exact ⟨by linarith [ha_mem.2, hb_mem.1], by linarith [hb_mem.2, ha_mem.1]⟩
  have hbar_sub_r : |(b / a) * r - r| ≤ α := by
    have heq : (b / a) * r - r = ((b - a) / a) * r := by field_simp [ha.ne']
    rw [heq, abs_mul, abs_div, abs_of_pos ha, abs_of_nonneg hr_nonneg]
    calc (|b - a| / a) * r ≤ (|b - a| / a) * a :=
          mul_le_mul_of_nonneg_left hr_lt_a.le (div_nonneg (abs_nonneg _) ha.le)
      _ = |b - a| := div_mul_cancel₀ _ ha.ne'
      _ ≤ α := hba_diff
  have hbar_sub_r' : |(b / a) * r - r'| ≤ (3 / 2 : ℝ) * α := by
    calc |(b / a) * r - r'| = |((b / a) * r - r) + (r - r')| := by ring_nf
      _ ≤ |(b / a) * r - r| + |r - r'| := abs_add_le _ _
      _ ≤ α + α / 2 := add_le_add hbar_sub_r hr_sub_r'
      _ = (3 / 2 : ℝ) * α := by ring
  have hd_mid : dist (φ r' x) (φ r' y) < α * ‖X (φ r' x)‖ :=
    (rescaledBowenDist_lt_iff hv hx_reg).mp hbowen r' hr'_mem
  have hnorm_y : ‖X (φ r' y)‖ ≤ 2 * ‖X (φ r' x)‖ := by
    refine (hwendy (φ r' x) (φ r' y) ?_).2
    exact hd_mid.le.trans (mul_le_mul_of_nonneg_right hα_rw (norm_nonneg _))
  have hd_left : dist (φ r x) (φ r' x) ≤ (C_high / 2) * α * ‖X (φ r' x)‖ := by
    have hstep : φ r x = φ (r - r') (φ r' x) := by rw [← φ.map_add, sub_add_cancel]
    have hτ1 : |r - r'| ≤ τ_disp := hr_sub_r'.trans (by linarith)
    rw [dist_comm, hstep]
    calc dist (φ r' x) (φ (r - r') (φ r' x))
        ≤ C_high * |r - r'| * ‖X (φ r' x)‖ := (hdisp (φ r' x) (r - r') hτ1).2
      _ ≤ C_high * (α / 2) * ‖X (φ r' x)‖ := by gcongr
      _ = (C_high / 2) * α * ‖X (φ r' x)‖ := by ring
  have hd_right : dist (φ r' y) (φ ((b / a) * r) y) ≤ 3 * C_high * α * ‖X (φ r' x)‖ := by
    have hstep : φ ((b / a) * r) y = φ ((b / a) * r - r') (φ r' y) := by
      rw [← φ.map_add, sub_add_cancel]
    rw [hstep]
    calc dist (φ r' y) (φ ((b / a) * r - r') (φ r' y))
        ≤ C_high * |(b / a) * r - r'| * ‖X (φ r' y)‖ :=
          (hdisp (φ r' y) ((b / a) * r - r') (hbar_sub_r'.trans hα_τ)).2
      _ ≤ C_high * ((3 / 2 : ℝ) * α) * (2 * ‖X (φ r' x)‖) := by gcongr
      _ = 3 * C_high * α * ‖X (φ r' x)‖ := by ring
  have hnorm_x : ‖X (φ r' x)‖ ≤ C_cope * Real.exp L_cope * ‖X (φ r x)‖ := by
    have hstep : φ r' x = φ (r' - r) (φ r x) := by rw [← φ.map_add, sub_add_cancel]
    have habs1 : |r' - r| ≤ 1 := by
      rw [abs_sub_comm]
      exact hr_sub_r'.trans (by linarith)
    rw [hstep]
    calc ‖X (φ (r' - r) (φ r x))‖
        ≤ C_cope * Real.exp (L_cope * |r' - r|) * ‖X (φ r x)‖ := (hcope (φ r x) (r' - r)).2
      _ ≤ C_cope * Real.exp (L_cope * 1) * ‖X (φ r x)‖ := by gcongr
      _ = C_cope * Real.exp L_cope * ‖X (φ r x)‖ := by ring_nf
  have hcoef_le :
      (C_high / 2) * α * ‖X (φ r' x)‖ + α * ‖X (φ r' x)‖ + 3 * C_high * α * ‖X (φ r' x)‖ ≤
        (1 + 4 * C_high) * α * ‖X (φ r' x)‖ := by
    have hprod_nn : 0 ≤ α * ‖X (φ r' x)‖ := mul_nonneg hα.le (norm_nonneg _)
    calc (C_high / 2) * α * ‖X (φ r' x)‖ + α * ‖X (φ r' x)‖ + 3 * C_high * α * ‖X (φ r' x)‖
        = (1 + (7 / 2 : ℝ) * C_high) * (α * ‖X (φ r' x)‖) := by ring
      _ ≤ (1 + 4 * C_high) * (α * ‖X (φ r' x)‖) :=
          mul_le_mul_of_nonneg_right (by linarith) hprod_nn
      _ = (1 + 4 * C_high) * α * ‖X (φ r' x)‖ := by ring
  rw [hφsx, hφhsy]
  calc dist (φ r x) (φ ((b / a) * r) y)
      ≤ dist (φ r x) (φ r' x) + dist (φ r' x) (φ r' y) + dist (φ r' y) (φ ((b / a) * r) y) :=
        dist_triangle4 _ _ _ _
    _ ≤ (C_high / 2) * α * ‖X (φ r' x)‖ + α * ‖X (φ r' x)‖ +
          3 * C_high * α * ‖X (φ r' x)‖ := add_le_add (add_le_add hd_left hd_mid.le) hd_right
    _ ≤ (1 + 4 * C_high) * α * ‖X (φ r' x)‖ := hcoef_le
    _ ≤ (1 + 4 * C_high) * α * (C_cope * Real.exp L_cope * ‖X (φ r x)‖) := by gcongr
    _ = (K_sep * α) * ‖X (φ r x)‖ := by
        dsimp only [K_sep]
        ring

private def HasOrbitExpansivity (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) : Prop :=
  let φ := flowOfVecField X hv
  ∃ δ₀ > 0, ∀ (x y : M) (h : ℝ ≃ₜ ℝ), StrictMono h → h 0 = 0 →
    (∀ s : ℝ, dist (φ s x) (φ (h s) y) ≤ δ₀ * ‖X (φ s x)‖) →
    y ∈ Flow.orbit φ x

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
private lemma hasOrbitExpansivity_of_isRescalingExpansive {X : (x : M) → TangentSpace I x}
    {hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))}
    (hexp : IsRescalingExpansive X hv) :
    HasOrbitExpansivity X hv := by
  obtain ⟨δ₀, hδ₀, hres⟩ := isRescalingExpansive_iff.mp hexp 1 zero_lt_one
  refine ⟨δ₀, hδ₀, fun x y h hmono h0 hdist ↦ ?_⟩
  obtain ⟨s, _, hs⟩ := hres x y h hmono hdist
  rw [h0, Flow.map_zero_apply] at hs
  exact (Flow.mem_orbit_iff _).mpr ⟨s, hs.symm⟩

omit [IsRiemannianManifold I M] in
private lemma hasOrbitExpansivity_of_isKStarExpansive {X : (x : M) → TangentSpace I x}
    {hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))}
    (hexp : IsKStarExpansive X hv) :
    HasOrbitExpansivity X hv := by
  let φ := flowOfVecField X hv
  obtain ⟨δ_k, hδ_k, hkstar⟩ := isKStarExpansive_iff.mp hexp 1 zero_lt_one
  set S := max (supNorm X) 1
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨δ_k / S, div_pos hδ_k hS_pos, fun x y h hmono h0 hdist ↦ ?_⟩
  have hdist_unif : ∀ s : ℝ, dist (φ s x) (φ (h s) y) ≤ δ_k := fun s ↦ by
    have hnorm_le : ‖X (φ s x)‖ ≤ S :=
      (norm_le_supNorm hv.continuous (φ s x)).trans (le_max_left _ _)
    calc dist (φ s x) (φ (h s) y) ≤ (δ_k / S) * ‖X (φ s x)‖ := hdist s
      _ ≤ (δ_k / S) * S := mul_le_mul_of_nonneg_left hnorm_le (div_nonneg hδ_k.le hS_pos.le)
      _ = δ_k := div_mul_cancel₀ δ_k hS_pos.ne'
  obtain ⟨s₀, τ, _, h_eq⟩ := hkstar x y h hmono h0 hdist_unif
  refine (Flow.mem_orbit_iff φ).mpr ⟨-(h s₀) + τ, ?_⟩
  rw [φ.map_add, ← h_eq, φ.map_neg_apply_map]

private lemma encard_le_of_forall_finset {α : Type*} {s : Set α} {N : ℕ∞}
    (h : ∀ F : Finset s, (F.card : ℕ∞) ≤ N) : s.encard ≤ N := by
  classical
  cases N with
  | top => exact le_top
  | coe n =>
    by_cases hfin : s.Finite
    · let emb : ↥hfin.toFinset ↪ s :=
        ⟨fun x ↦ ⟨x.1, hfin.mem_toFinset.mp x.2⟩,
          fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : s → α) h)⟩
      let F : Finset s := hfin.toFinset.attach.map emb
      have hcard : F.card = hfin.toFinset.card := by simp [F]
      rw [hfin.encard_eq_coe_toFinset_card, ← hcard]
      exact h F
    · have : Infinite s := Set.infinite_coe_iff.mpr hfin
      obtain ⟨F, hF⟩ := Infinite.exists_subset_card_eq s (n + 1)
      have hle := h F
      rw [hF] at hle
      exact absurd (ENat.natCast_le_natCast.mp hle) (by omega)

private lemma exists_periodicOrbitCountBetween_le_of_hasOrbitExpansivity
    (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (horb_exp : HasOrbitExpansivity X hv)
    (hiso : IsDynamicallyIsolatedSing X hv) :
    ∃ δ > 0, ∃ α₀ > 0, ∀ {α : ℝ}, 0 < α → α ≤ α₀ → ∀ {t : ℝ}, 0 ≤ t →
      periodicOrbitCountBetween (flowOfVecField X hv) t (α / 2) ≤
        rescaledSepMaxcardOn X (flowOfVecField X hv) t α (levelSet X δ) := by
  classical
  let φ := flowOfVecField X hv
  obtain ⟨δ, hδ_pos, hinter⟩ := exists_pos_forall_closedOrbit_inter_levelSet X hv hiso
  obtain ⟨δ₀, hδ₀_pos, hexp⟩ := horb_exp
  obtain ⟨r_sep, K_sep, hr_sep, hK_sep, hreparam⟩ := exists_closedOrbit_reparam_dist_bound X hv
  set α₀ := min r_sep (δ₀ / K_sep)
  have hα₀_pos : 0 < α₀ := lt_min hr_sep (div_pos hδ₀_pos hK_sep)
  refine ⟨δ, hδ_pos, α₀, hα₀_pos, fun {α} hα hα_le {t} ht ↦ ?_⟩
  have hα_r : α ≤ r_sep := hα_le.trans (min_le_left _ _)
  have hKα_le : K_sep * α ≤ δ₀ := by
    have h1 : α ≤ δ₀ / K_sep := hα_le.trans (min_le_right _ _)
    calc K_sep * α ≤ K_sep * (δ₀ / K_sep) := mul_le_mul_of_nonneg_left h1 hK_sep.le
      _ = δ₀ := mul_div_cancel₀ δ₀ hK_sep.ne'
  set S_orb : Set (Flow.ClosedOrbit φ) :=
    {γ : Flow.ClosedOrbit φ | γ.IsPrimitive ∧ γ.period ∈ Icc (t - α / 2) (t + α / 2)}
  choose pt hpt_sup hpt_lev using fun γ : S_orb ↦ hinter γ.1
  have hpt_reg : ∀ γ : S_orb, pt γ ∈ regSet X := fun γ ↦
    levelSet_subset_regSet hδ_pos (hpt_lev γ)
  have hpt_sep : ∀ γ₁ γ₂ : S_orb, γ₁ ≠ γ₂ →
      α ≤ rescaledBowenDist X φ t (pt γ₁) (pt γ₂) := by
    intro γ₁ γ₂ hne
    by_contra hlt
    push Not at hlt
    have ha_pos : 0 < γ₁.1.period := γ₁.1.period_pos
    have hb_pos : 0 < γ₂.1.period := γ₂.1.period_pos
    have hxa : φ γ₁.1.period (pt γ₁) = pt γ₁ :=
      (closedOrbit_properties_of_mem_support (hpt_sup γ₁)).1
    have hyb : φ γ₂.1.period (pt γ₂) = pt γ₂ :=
      (closedOrbit_properties_of_mem_support (hpt_sup γ₂)).1
    have hdist_all : ∀ s : ℝ,
        dist (φ s (pt γ₁)) (φ (linearScaleHomeomorph ha_pos hb_pos s) (pt γ₂)) ≤
          δ₀ * ‖X (φ s (pt γ₁))‖ := fun s ↦
      (hreparam hα hα_r ht ha_pos hb_pos γ₁.2.2 γ₂.2.2 (hpt_reg γ₁) hxa hyb hlt s).trans
        (mul_le_mul_of_nonneg_right hKα_le (norm_nonneg _))
    have horb := hexp (pt γ₁) (pt γ₂) (linearScaleHomeomorph ha_pos hb_pos)
      (strictMono_linearScaleHomeomorph ha_pos hb_pos)
      (linearScaleHomeomorph_zero ha_pos hb_pos) hdist_all
    exact hne (Subtype.ext (eq_of_isPrimitive_of_mem_orbit γ₁.2.1 γ₂.2.1
      (hpt_sup γ₁) (hpt_sup γ₂) horb))
  have hpt_inj : Function.Injective pt := by
    intro γ₁ γ₂ heq
    by_contra hne
    have hge := hpt_sep γ₁ γ₂ hne
    rw [heq, rescaledBowenDist_self] at hge
    linarith
  rw [periodicOrbitCountBetween_def]
  refine encard_le_of_forall_finset fun F ↦ ?_
  let E_fin : Finset M := F.image pt
  have hcard : E_fin.card = F.card := Finset.card_image_of_injective F hpt_inj
  have hE_sep : IsRescaledSepOn X φ t α (levelSet X δ) E_fin := by
    rw [isRescaledSepOn_iff_pairwise hα]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨γ, _, rfl⟩
      exact hpt_lev γ
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨γ₁, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨γ₂, _, rfl⟩
      exact hpt_sep γ₁ γ₂ (fun h ↦ hxy (congrArg pt h))
  rw [← hcard]
  exact card_le_rescaledSepMaxcardOn hE_sep

/-- **Inequality `poro` (`\eqref{poro}`)**: if `X` is rescaling expansive and `Sing(X)` is
dynamically isolated, there exist `δ > 0` and `α₀ > 0` such that for all `0 < α ≤ α₀` and `t ≥ 0`,
`v_{α/2}(t) ≤ S^*(t, α, M_δ)`. -/
theorem exists_periodicOrbitCountBetween_le_rescaledSepMaxcardOn (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hexp : IsRescalingExpansive X hv) (hiso : IsDynamicallyIsolatedSing X hv) :
    ∃ δ > 0, ∃ α₀ > 0, ∀ {α : ℝ}, 0 < α → α ≤ α₀ → ∀ {t : ℝ}, 0 ≤ t →
      periodicOrbitCountBetween (flowOfVecField X hv) t (α / 2) ≤
        rescaledSepMaxcardOn X (flowOfVecField X hv) t α (levelSet X δ) :=
  exists_periodicOrbitCountBetween_le_of_hasOrbitExpansivity X hv
    (hasOrbitExpansivity_of_isRescalingExpansive hexp) hiso

/-- **Inequality `poro` for $k^*$-expansive vector fields**: if `X` is $k^*$-expansive and
`Sing(X)` is dynamically isolated, there exist `δ > 0` and `α₀ > 0` such that for all `0 < α ≤ α₀`
and `t ≥ 0`, `v_{α/2}(t) ≤ S^*(t, α, M_δ)`. -/
theorem exists_periodicOrbitCountBetween_le_of_isKStarExpansive (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hexp : IsKStarExpansive X hv) (hiso : IsDynamicallyIsolatedSing X hv) :
    ∃ δ > 0, ∃ α₀ > 0, ∀ {α : ℝ}, 0 < α → α ≤ α₀ → ∀ {t : ℝ}, 0 ≤ t →
      periodicOrbitCountBetween (flowOfVecField X hv) t (α / 2) ≤
        rescaledSepMaxcardOn X (flowOfVecField X hv) t α (levelSet X δ) :=
  exists_periodicOrbitCountBetween_le_of_hasOrbitExpansivity X hv
    (hasOrbitExpansivity_of_isKStarExpansive hexp) hiso

private lemma encard_biUnion_finset_le {α β : Type*} (s : Finset α) (f : α → Set β) :
    (⋃ a ∈ s, f a).encard ≤ ∑ a ∈ s, (f a).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

private lemma enat_natCast_mul_lt_top (n : ℕ) {x : ℕ∞} (hx : x < ⊤) :
    (n : ℕ∞) * x < ⊤ := by
  cases x with
  | top => exact absurd rfl hx.ne
  | coe m => exact_mod_cast ENat.natCast_lt_top (n * m)

omit [IsRiemannianManifold I M] in
/-- Covering `[0, t]` by `⌈t / α⌉` windows of half-width `α / 2` yields
`v(t) ≤ ⌈t / α⌉ * S^*(t + α, α, M_δ)` for all `t ≥ 0` (repairing the off-by-one `⌊t / α⌋` sum on
lines 1130–1136). -/
private lemma periodicOrbitCount_le_ceil_mul_rescaledSepMaxcardOn
    {X : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {δ α P₀ : ℝ} (hδ : 0 < δ) (hα : 0 < α) (hαP : α / 2 < P₀)
    (hP₀ : ∀ γ : Flow.ClosedOrbit (flowOfVecField X hv), P₀ ≤ γ.period)
    (hporo : ∀ {s : ℝ}, 0 ≤ s →
      periodicOrbitCountBetween (flowOfVecField X hv) s (α / 2) ≤
        rescaledSepMaxcardOn X (flowOfVecField X hv) s α (levelSet X δ))
    {t : ℝ} (ht : 0 ≤ t) :
    periodicOrbitCount (flowOfVecField X hv) t ≤
      (Nat.ceil (t / α) : ℕ∞) *
        rescaledSepMaxcardOn X (flowOfVecField X hv) (t + α) α (levelSet X δ) := by
  let φ := flowOfVecField X hv
  set N : ℕ := Nat.ceil (t / α)
  have hsub : {γ : Flow.ClosedOrbit φ | γ.IsPrimitive ∧ γ.period ≤ t} ⊆
      ⋃ n ∈ Finset.Icc 1 N,
        {γ : Flow.ClosedOrbit φ |
          γ.IsPrimitive ∧ γ.period ∈ Icc ((n : ℝ) * α - α / 2) ((n : ℝ) * α + α / 2)} := by
    intro γ ⟨hprim, hper_t⟩
    have hper_low : α / 2 < γ.period := hαP.trans_le (hP₀ γ)
    set q : ℝ := γ.period / α + 1 / 2
    have hq_gt_one : 1 < q := by
      have : (1 / 2 : ℝ) < γ.period / α := by
        rw [lt_div_iff₀ hα]
        linarith
      dsimp only [q]; linarith
    set n : ℕ := Nat.floor q
    have hn_ge_one : 1 ≤ n := Nat.floor_pos.mpr hq_gt_one.le
    have hq_lt : q < ((N + 1 : ℕ) : ℝ) := by
      have htN : t / α ≤ (N : ℝ) := Nat.le_ceil (t / α)
      have hpa : γ.period / α ≤ t / α := div_le_div_of_nonneg_right hper_t hα.le
      push_cast
      dsimp only [q]
      linarith
    have hn_le_N : n ≤ N := Nat.le_of_lt_succ ((Nat.floor_lt (by positivity)).mpr hq_lt)
    refine mem_biUnion (Finset.mem_Icc.mpr ⟨hn_ge_one, hn_le_N⟩) ⟨hprim, ?_, ?_⟩
    · have hn_le_q : (n : ℝ) ≤ q := Nat.floor_le (by positivity)
      have hmul := mul_le_mul_of_nonneg_right hn_le_q hα.le
      dsimp only [q] at hmul
      have hsimp : (γ.period / α + 1 / 2) * α = γ.period + α / 2 := by field_simp [hα.ne']
      linarith
    · have hq_lt_n1 : q < (n : ℝ) + 1 := Nat.lt_floor_add_one q
      have hmul := mul_lt_mul_of_pos_right hq_lt_n1 hα
      dsimp only [q] at hmul
      have hsimp : (γ.period / α + 1 / 2) * α = γ.period + α / 2 := by field_simp [hα.ne']
      linarith
  have hN_le : (N : ℝ) * α ≤ t + α := by
    have hceil : (N : ℝ) < t / α + 1 := Nat.ceil_lt_add_one (div_nonneg ht hα.le)
    have hmul := mul_le_mul_of_nonneg_right hceil.le hα.le
    have hsimp : (t / α + 1) * α = t + α := by field_simp [hα.ne']
    linarith
  have hlev_reg : levelSet X δ ⊆ regSet X := levelSet_subset_regSet hδ
  rw [periodicOrbitCount_def]
  calc {γ : Flow.ClosedOrbit φ | γ.IsPrimitive ∧ γ.period ≤ t}.encard
      ≤ (⋃ n ∈ Finset.Icc 1 N,
          {γ : Flow.ClosedOrbit φ |
            γ.IsPrimitive ∧
              γ.period ∈ Icc ((n : ℝ) * α - α / 2) ((n : ℝ) * α + α / 2)}).encard :=
        Set.encard_le_encard hsub
    _ ≤ ∑ n ∈ Finset.Icc 1 N, periodicOrbitCountBetween φ ((n : ℝ) * α) (α / 2) := by
        simpa only [periodicOrbitCountBetween_def] using encard_biUnion_finset_le (Finset.Icc 1 N) _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, rescaledSepMaxcardOn X φ ((n : ℝ) * α) α (levelSet X δ) :=
        Finset.sum_le_sum fun n _ ↦ hporo (by positivity)
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, rescaledSepMaxcardOn X φ (t + α) α (levelSet X δ) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
        have hna : (n : ℝ) * α ≤ t + α :=
          (mul_le_mul_of_nonneg_right hnN hα.le).trans hN_le
        exact rescaledSepMaxcardOn_mono_time X hv hna hα hlev_reg
    _ = ((Finset.Icc 1 N).card : ℕ∞) *
          rescaledSepMaxcardOn X φ (t + α) α (levelSet X δ) := by
        simp [nsmul_eq_mul]
    _ ≤ (N : ℕ∞) * rescaledSepMaxcardOn X φ (t + α) α (levelSet X δ) := by
        have hcard : ((Finset.Icc 1 N).card : ℕ∞) ≤ (N : ℕ∞) := by simp
        exact mul_le_mul_of_nonneg_right hcard bot_le

private lemma periodicOrbitCount_lt_top_of_hasOrbitExpansivity
    (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (horb_exp : HasOrbitExpansivity X hv)
    (hiso : IsDynamicallyIsolatedSing X hv) (t : ℝ) :
    periodicOrbitCount (flowOfVecField X hv) t < ⊤ := by
  let φ := flowOfVecField X hv
  obtain ⟨P₀, hP₀_pos, hP₀⟩ := exists_pos_le_closedOrbit_period X hv
  obtain ⟨r₁, hr₁, hpack_le⟩ := rescaledSepMaxcardOn_le_rescaledSpanMincardOn_quarter X hv
  obtain ⟨δ, hδ_pos, α₀, hα₀_pos, hporo_all⟩ :=
    exists_periodicOrbitCountBetween_le_of_hasOrbitExpansivity X hv horb_exp hiso
  set α := min α₀ (min P₀ (r₁ / 2))
  have hα_pos : 0 < α := lt_min hα₀_pos (lt_min hP₀_pos (by positivity))
  have hα_le : α ≤ α₀ := min_le_left _ _
  have hαP : α / 2 < P₀ := by
    have : α ≤ P₀ := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hα_r₁ : α < r₁ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr₁)
  set T := max t 0
  have hT_nonneg : 0 ≤ T := le_max_right t 0
  have hsub : periodicOrbitCount φ t ≤ periodicOrbitCount φ T := by
    rw [periodicOrbitCount_def, periodicOrbitCount_def]
    exact Set.encard_le_encard fun _ ⟨hp, hle⟩ ↦ ⟨hp, hle.trans (le_max_left t 0)⟩
  have hcov := periodicOrbitCount_le_ceil_mul_rescaledSepMaxcardOn hv hδ_pos hα_pos hαP hP₀
    (fun hs ↦ hporo_all hα_pos hα_le hs) hT_nonneg
  have hK_comp : IsCompact (levelSet X δ) := isCompact_levelSet hv.continuous δ
  have hK_reg : levelSet X δ ⊆ regSet X := levelSet_subset_regSet hδ_pos
  have hS_fin : rescaledSepMaxcardOn X φ (T + α) α (levelSet X δ) < ⊤ :=
    (hpack_le (by positivity) hα_pos hα_r₁ hK_reg).trans_lt
      (rescaledSpanMincardOn_lt_top hv (T + α) (by positivity) hK_comp hK_reg)
  have hprod_fin : (Nat.ceil (T / α) : ℕ∞) *
      rescaledSepMaxcardOn X φ (T + α) α (levelSet X δ) < ⊤ :=
    enat_natCast_mul_lt_top _ hS_fin
  exact (hsub.trans hcov).trans_lt hprod_fin

/-- Under rescaling expansivity and dynamically isolated `Sing(X)`, there are only finitely many
primitive periodic orbits of period at most `t` for every `t : ℝ`. -/
theorem periodicOrbitCount_lt_top (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hexp : IsRescalingExpansive X hv) (hiso : IsDynamicallyIsolatedSing X hv) (t : ℝ) :
    periodicOrbitCount (flowOfVecField X hv) t < ⊤ :=
  periodicOrbitCount_lt_top_of_hasOrbitExpansivity X hv
    (hasOrbitExpansivity_of_isRescalingExpansive hexp) hiso t

/-- Under $k^*$-expansivity and dynamically isolated `Sing(X)`, there are only finitely many
primitive periodic orbits of period at most `t` for every `t : ℝ`. -/
theorem periodicOrbitCount_lt_top_of_isKStarExpansive (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hexp : IsKStarExpansive X hv) (hiso : IsDynamicallyIsolatedSing X hv) (t : ℝ) :
    periodicOrbitCount (flowOfVecField X hv) t < ⊤ :=
  periodicOrbitCount_lt_top_of_hasOrbitExpansivity X hv
    (hasOrbitExpansivity_of_isKStarExpansive hexp) hiso t

private lemma periodicOrbitCount_limsup_le_of_hasOrbitExpansivity
    (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (horb_exp : HasOrbitExpansivity X hv)
    (hiso : IsDynamicallyIsolatedSing X hv) :
    Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
      atTop ≤ (rescaledTopEntropy X hv : EReal) := by
  let φ := flowOfVecField X hv
  obtain ⟨P₀, hP₀_pos, hP₀⟩ := exists_pos_le_closedOrbit_period X hv
  obtain ⟨δ, hδ_pos, α₀, hα₀_pos, hporo_all⟩ :=
    exists_periodicOrbitCountBetween_le_of_hasOrbitExpansivity X hv horb_exp hiso
  set α := min α₀ P₀
  have hα_pos : 0 < α := lt_min hα₀_pos hP₀_pos
  have hα_le : α ≤ α₀ := min_le_left _ _
  have hαP : α / 2 < P₀ := (half_lt_self hα_pos).trans_le (min_le_right _ _)
  have hKδ : IsCompact (levelSet X δ) ∧ levelSet X δ ⊆ regSet X :=
    ⟨isCompact_levelSet hv.continuous δ, levelSet_subset_regSet hδ_pos⟩
  set R : ℝ := rescaledTopEntropy X hv
  have hR_nonneg : 0 ≤ R := rescaledTopEntropy_nonneg X hv
  have hscale_le_R : rescaledSepEntropyOnScale X φ α (levelSet X δ) ≤ (R : EReal) := by
    calc rescaledSepEntropyOnScale X φ α (levelSet X δ)
        ≤ rescaledSepEntropyOnEReal X φ (levelSet X δ) := by
          rw [rescaledSepEntropyOnEReal_def]
          exact le_iSup₂ (f := fun ε (_ : ε ∈ Ioi (0 : ℝ)) ↦
            rescaledSepEntropyOnScale X φ ε (levelSet X δ)) α (mem_Ioi.mpr hα_pos)
      _ ≤ rescaledTopEntropyEReal X φ := by
          rw [rescaledTopEntropyEReal_eq_iSup_sep X hv]
          exact le_iSup₂ (f := fun K (_ : IsCompact K ∧ K ⊆ regSet X) ↦
            rescaledSepEntropyOnEReal X φ K) (levelSet X δ) hKδ
      _ = (R : EReal) := (coe_rescaledTopEntropy X hv).symm
  rw [← EReal.le_of_forall_lt_iff_le]
  intro z hz
  have hRz : R < z := EReal.coe_lt_coe_iff.mp hz
  have hz_nonneg : 0 ≤ z := hR_nonneg.trans hRz.le
  set η : ℝ := (z - R) / 3
  have hη : 0 < η := by dsimp only [η]; linarith
  have hscale_lt : rescaledSepEntropyOnScale X φ α (levelSet X δ) < ((R + η : ℝ) : EReal) :=
    lt_of_le_of_lt hscale_le_R (EReal.coe_lt_coe_iff.mpr (by linarith))
  rw [rescaledSepEntropyOnScale_def] at hscale_lt
  have hev_s : ∀ᶠ s : ℝ in atTop,
      enatLogRate (rescaledSepMaxcardOn X φ s α (levelSet X δ)) s < ((R + η : ℝ) : EReal) :=
    Filter.eventually_lt_of_limsup_lt hscale_lt
  have htend_shift : Tendsto (fun t : ℝ ↦ t + α) atTop atTop :=
    tendsto_atTop_add_const_right atTop α tendsto_id
  have hev_shift : ∀ᶠ t : ℝ in atTop,
      enatLogRate (rescaledSepMaxcardOn X φ (t + α) α (levelSet X δ)) (t + α) <
        ((R + η : ℝ) : EReal) :=
    htend_shift.eventually hev_s
  set C_poly : ℝ := (1 / α + 1) * Real.exp ((R + η) * α) / η + 1
  have hC_poly : 0 < C_poly := by positivity
  have hev_exp : ∀ᶠ t : ℝ in atTop, C_poly ≤ Real.exp (η * t) :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop' hη)).eventually_ge_atTop C_poly
  refine Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le atTop fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), hev_shift, hev_exp] with t ht1 hS_rate hexp_t
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have htα_pos : 0 < t + α := by positivity
  set S_val := rescaledSepMaxcardOn X φ (t + α) α (levelSet X δ)
  have hS_ne_top : S_val ≠ ⊤ := by
    intro htop
    rw [htop, enatLogRate_top] at hS_rate
    exact absurd hS_rate (not_lt_of_ge le_top)
  have hS_lt_top : S_val < ⊤ := lt_top_iff_ne_top.mpr hS_ne_top
  have hS_exp : (S_val.toNat : ℝ) ≤ Real.exp ((R + η) * (t + α)) := by
    cases hS_eq : S_val with
    | top => exact absurd hS_eq hS_ne_top
    | coe m =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [(Real.exp_pos _).le]
      · rw [hS_eq, enatLogRate_coe_of_pos hm, EReal.coe_lt_coe_iff,
          div_lt_iff₀ htα_pos] at hS_rate
        have hm' : (0 : ℝ) < m := by exact_mod_cast hm
        have hle := Real.exp_le_exp.mpr hS_rate.le
        rwa [Real.exp_log hm'] at hle
  have hcov : periodicOrbitCount φ t ≤ (Nat.ceil (t / α) : ℕ∞) * S_val :=
    periodicOrbitCount_le_ceil_mul_rescaledSepMaxcardOn hv hδ_pos hα_pos hαP hP₀
      (fun hs ↦ hporo_all hα_pos hα_le hs) ht0.le
  set N := Nat.ceil (t / α)
  have hv_ne_top : periodicOrbitCount φ t ≠ ⊤ :=
    (hcov.trans_lt (enat_natCast_mul_lt_top N hS_lt_top)).ne
  have hv_toNat : (periodicOrbitCount φ t).toNat ≤ N * S_val.toNat := by
    cases hv_eq : periodicOrbitCount φ t with
    | top => exact absurd hv_eq hv_ne_top
    | coe k =>
      cases hS_eq : S_val with
      | top => exact absurd hS_eq hS_ne_top
      | coe m =>
        rw [hv_eq, hS_eq] at hcov
        exact_mod_cast hcov
  have hN_bound : (N : ℝ) * Real.exp ((R + η) * α) ≤ Real.exp (2 * η * t) := by
    have hN_le : (N : ℝ) ≤ t / α + 1 := (Nat.ceil_lt_add_one (div_nonneg ht0.le hα_pos.le)).le
    have ht_lin : t / α + 1 ≤ (1 / α + 1) * t := by
      calc t / α + 1 ≤ t / α + t := by linarith
        _ = (1 / α + 1) * t := by ring
    have hηt_le : η * t ≤ Real.exp (η * t) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (η * t))
    have ht_le_exp : t ≤ Real.exp (η * t) / η := (le_div_iff₀ hη).mpr (by linarith)
    calc (N : ℝ) * Real.exp ((R + η) * α)
        ≤ ((1 / α + 1) * t) * Real.exp ((R + η) * α) :=
          mul_le_mul_of_nonneg_right (hN_le.trans ht_lin) (Real.exp_pos _).le
      _ ≤ ((1 / α + 1) * (Real.exp (η * t) / η)) * Real.exp ((R + η) * α) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ht_le_exp (by positivity)) (Real.exp_pos _).le
      _ = (((1 / α + 1) * Real.exp ((R + η) * α) / η)) * Real.exp (η * t) := by ring
      _ ≤ C_poly * Real.exp (η * t) := by
          dsimp only [C_poly]; nlinarith [Real.exp_pos (η * t)]
      _ ≤ Real.exp (η * t) * Real.exp (η * t) := by gcongr
      _ = Real.exp (2 * η * t) := by rw [← Real.exp_add]; ring_nf
  refine enatLogRate_le_coe ht0 hz_nonneg hv_ne_top ?_
  calc ((periodicOrbitCount φ t).toNat : ℝ)
      ≤ ((N * S_val.toNat : ℕ) : ℝ) := by exact_mod_cast hv_toNat
    _ = (N : ℝ) * (S_val.toNat : ℝ) := by push_cast; rfl
    _ ≤ (N : ℝ) * Real.exp ((R + η) * (t + α)) := by gcongr
    _ = ((N : ℝ) * Real.exp ((R + η) * α)) * Real.exp ((R + η) * t) := by
        rw [show (R + η) * (t + α) = (R + η) * α + (R + η) * t by ring, Real.exp_add]
        ring
    _ ≤ Real.exp (2 * η * t) * Real.exp ((R + η) * t) := by gcongr
    _ = Real.exp (z * t) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [η]
        ring

/-- **Main Theorem Item (6) (`\eqref{precatorinho}`, extended `EReal` form)**: if a $C^1$ vector
field `X` on a closed Riemannian manifold `M` is rescaling expansive and `Sing(X)` is dynamically
isolated, then `limsup_{t → ∞} t⁻¹ log v(t) ≤ e^*(X)` in `EReal`. -/
theorem periodicOrbitCount_limsup_le_rescaledTopEntropy (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hexp : IsRescalingExpansive X hv) (hiso : IsDynamicallyIsolatedSing X hv) :
    Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
      atTop ≤ (rescaledTopEntropy X hv : EReal) :=
  periodicOrbitCount_limsup_le_of_hasOrbitExpansivity X hv
    (hasOrbitExpansivity_of_isRescalingExpansive hexp) hiso

/-- **Main Theorem Item (6) (`\eqref{precatorinho}`, `ℝ`-valued form)**: if `X` is rescaling
expansive and `Sing(X)` is dynamically isolated, then `limsup_{t → ∞} t⁻¹ log v(t) < ⊤` and
`(limsup_{t → ∞} t⁻¹ log v(t)).toReal ≤ e^*(X)`. -/
theorem periodicOrbitCount_toReal_limsup_le_rescaledTopEntropy (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hexp : IsRescalingExpansive X hv) (hiso : IsDynamicallyIsolatedSing X hv) :
    Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
        atTop < ⊤ ∧
      (Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
        atTop).toReal ≤ rescaledTopEntropy X hv := by
  have hle := periodicOrbitCount_limsup_le_rescaledTopEntropy X hv hexp hiso
  have hnn : (0 : EReal) ≤ Filter.limsup
      (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t) atTop :=
    le_limsup_of_frequently_le
      ((eventually_gt_atTop (0 : ℝ)).frequently.mono fun _ ht ↦ enatLogRate_nonneg ht)
  exact ⟨lt_of_le_of_lt hle (EReal.coe_lt_top _), by
    simpa using EReal.toReal_le_toReal hle (lt_of_lt_of_le EReal.bot_lt_zero hnn).ne'
      (EReal.coe_ne_top _)⟩

/-- **Corollary 1 (`\eqref{precatorinho}` for $k^*$-expansive vector fields, `EReal` form)**: if a
$C^1$ vector field `X` on a closed Riemannian manifold `M` is $k^*$-expansive and `Sing(X)` is
dynamically isolated, then `limsup_{t → ∞} t⁻¹ log v(t) ≤ e^*(X)` in `EReal`. -/
theorem periodicOrbitCount_limsup_le_rescaledTopEntropy_of_isKStarExpansive
    (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hexp : IsKStarExpansive X hv) (hiso : IsDynamicallyIsolatedSing X hv) :
    Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
      atTop ≤ (rescaledTopEntropy X hv : EReal) :=
  periodicOrbitCount_limsup_le_of_hasOrbitExpansivity X hv
    (hasOrbitExpansivity_of_isKStarExpansive hexp) hiso

/-- **Corollary 1 (`\eqref{precatorinho}` for $k^*$-expansive vector fields, `ℝ`-valued form)**: if
`X` is $k^*$-expansive and `Sing(X)` is dynamically isolated, then
`limsup_{t → ∞} t⁻¹ log v(t) < ⊤` and `(limsup_{t → ∞} t⁻¹ log v(t)).toReal ≤ e^*(X)`. -/
theorem periodicOrbitCount_toReal_limsup_le_of_isKStarExpansive
    (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hexp : IsKStarExpansive X hv) (hiso : IsDynamicallyIsolatedSing X hv) :
    Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
        atTop < ⊤ ∧
      (Filter.limsup (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t)
        atTop).toReal ≤ rescaledTopEntropy X hv := by
  have hle := periodicOrbitCount_limsup_le_rescaledTopEntropy_of_isKStarExpansive X hv hexp hiso
  have hnn : (0 : EReal) ≤ Filter.limsup
      (fun t : ℝ ↦ enatLogRate (periodicOrbitCount (flowOfVecField X hv) t) t) atTop :=
    le_limsup_of_frequently_le
      ((eventually_gt_atTop (0 : ℝ)).frequently.mono fun _ ht ↦ enatLogRate_nonneg ht)
  exact ⟨lt_of_le_of_lt hle (EReal.coe_lt_top _), by
    simpa using EReal.toReal_le_toReal hle (lt_of_lt_of_le EReal.bot_lt_zero hnn).ne'
      (EReal.coe_ne_top _)⟩

end PeriodicOrbitBounds

end

end Papers.arxiv_2506_02383

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Petit, Geertrui Van de Voorde,
   "On certain blocking sets and the minimum weight of the code of generalised polygons",
   arXiv:2511.07697 (v1), https://arxiv.org/abs/2511.07697v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07697.TraceExclusionsThree
public import Papers.arxiv_2511_07697.ParameterBounds

/-!
# Main Polygon-Code Minimum Weight Theorem (Section 3.2)

Formalization of Section 3.2 (`main.tex`, lines 806–849) of
`arXiv:2511.07697v1`, proved completely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Concrete `W(2)` and `Q^-(5, 2)` witnesses are provided in
`Papers/arxiv_2511_07697/NonVacuityWitness.lean`.

## Main declarations

- `Papers.arxiv_2511_07697.polygonCode_minDist`: the minimum distance of `polygonCode F P L`
  is `s + 1`.
- `Papers.arxiv_2511_07697.main_polygonCode_minWeight`: the full Theorem `\label{main}`
  (`main.tex`, lines 808–816): the minimum distance of `polygonCode F P L` is `s + 1`, every
  minimum-weight codeword has support forming a distance `d`-trace `IsDistTrace P L m d c.support`
  with `1 ≤ d ≤ m - 1` and `s < t → Odd d` (excluding `d = m` unconditionally across `m = 2`,
  `m = 3`, `m = 4` via `feitHigman_weak`, and `m ≥ 5` via `higman_haemersRoos_thick`), and in a
  thick generalised quadrangle with `s < t` every minimum-weight codeword is a nonzero scalar
  multiple of a line incidence vector.

## Source correspondence

- `main.tex` (`arXiv:2511.07697v1`, lines 806–849):
  - Theorem `\label{main}` (lines 808–839): `polygonCode_minDist`, `main_polygonCode_minWeight`.

## Formalization Notes

- None for Theorem `\label{main}`: while line 837 of `main.tex` appeals directly to Theorem
  `\label{distanceTraces}` (`1 ≤ d ≤ m`) and leaves `d = m` unaddressed beyond `m = 2` with
  `s < t`, `1 ≤ d ≤ m - 1` holds unconditionally for all `m ≥ 2` and all fields `F` satisfying the
  standing alternating-sum condition, as proved in `main_polygonCode_minWeight` (via
  `contradict_m_eq_two_uncond`, `contradict_m_eq_three_uncond`, `feitHigman_weak`, and
  `higman_haemersRoos_thick`).
-/

public section

namespace Papers.arxiv_2511_07697

open Configuration

/-! ### Section 1: Algebraic Lower Bound and Line-Support Characterization -/

section PolygonCodeHelpers

private lemma altGeomSum_ne_zero_of_pos {F : Type*} [CommRing F] [Nontrivial F] {m s : ℕ}
    (hF : ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → altGeomSum F s k ≠ 0) :
    ∀ j : ℕ, j < m → altGeomSum F s j ≠ 0 := by
  intro j hj
  rcases j with _ | j
  · rw [altGeomSum_zero]
    exact one_ne_zero
  · exact hF (j + 1) (by omega) (by omega)

private lemma not_two_mul_sq_eq_sq : ∀ a b : ℕ, a ≠ 0 → 2 * (a * a) ≠ b * b
  | 0, _, ha => absurd rfl ha
  | a + 1, b, _ => fun h ↦ by
    have hb_even : b % 2 = 0 := by
      have hm := congrArg (· % 2) h
      rcases Nat.mod_two_eq_zero_or_one b with r | r <;> simp [Nat.mul_mod, r] at hm ⊢
    obtain ⟨b', rfl⟩ : ∃ b', b = 2 * b' := ⟨b / 2, by omega⟩
    have ha_sq : (a + 1) * (a + 1) = 2 * (b' * b') := by nlinarith
    have ha_even : (a + 1) % 2 = 0 := by
      have hm := congrArg (· % 2) ha_sq
      rcases Nat.mod_two_eq_zero_or_one (a + 1) with r | r <;> simp [Nat.mul_mod, r] at hm ⊢
    obtain ⟨a', ha'⟩ : ∃ a', a + 1 = 2 * a' := ⟨(a + 1) / 2, by omega⟩
    exact not_two_mul_sq_eq_sq a' b' (by omega) (by rw [ha'] at ha_sq; nlinarith)
termination_by a => a

private lemma exists_lineIndicator_weight_eq {F P L : Type*} [Field F] [DecidableEq F]
    [Membership P L] [Fintype P] {m s t : ℕ} [IsWeakGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] :
    ∃ l₀ : L, lineIndicator F P l₀ ≠ 0 ∧ hammingNorm (lineIndicator F P l₀) = s + 1 := by
  obtain ⟨l₀⟩ := IsWeakGeneralizedPolygon.nonempty_lines (P := P) (L := L) (n := 2 * m)
  obtain ⟨p₀, _, hp₀l₀, -⟩ :=
    IsWeakGeneralizedPolygon.two_le_pointsOn (P := P) (L := L) (n := 2 * m) l₀
  have hl₀_ne : lineIndicator F P l₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun h p₀
    change lineIndicator F P l₀ p₀ = 0 at h0
    rw [lineIndicator_apply_of_mem hp₀l₀] at h0
    exact one_ne_zero h0
  have hl₀_wt : hammingNorm (lineIndicator F P l₀) = s + 1 := by
    rw [← ncard_support_eq_hammingNorm, support_lineIndicator,
      HasPolygonOrder.ncard_pointsOn (s := s) (t := t) l₀]
  exact ⟨l₀, hl₀_ne, hl₀_wt⟩

private lemma add_one_le_hammingNorm_of_polygonCode {F P L : Type*} [Field F] [DecidableEq F]
    [Membership P L] [Fintype P] {m s t : ℕ} [IsWeakGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] (hst : s ≤ t)
    (hF : ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → altGeomSum F s k ≠ 0) :
    ∀ c ∈ polygonCode F P L, c ≠ 0 → s + 1 ≤ hammingNorm c := by
  intro c hc hc0
  have hnonvanish := altGeomSum_ne_zero_of_pos hF
  have hsupp : ∀ v : P, Function.support (weightedPointVec F P L m s v) =
      pointBall P L (2 * (m : ℤ) - 2) (Sum.inl v) :=
    support_weightedPointVec_eq hnonvanish
  by_contra hlt
  have hc_card : c.support.ncard < s + 1 := by
    rw [ncard_support_eq_hammingNorm]
    omega
  obtain ⟨v₀, hv₀⟩ := exists_point_dotProduct_weightedPointVec_eq_zero (F := F) (P := P)
    (L := L) (m := m) (s := s) (t := t) hc_card
  have hall_zero : ∀ v : P, c ⬝ᵥ weightedPointVec F P L m s v = 0 := fun v ↦
    (dotProduct_weightedPointVec_eq (t := t) hc v v₀).trans hv₀
  have hcov : ∀ l : L, ∃ v : P,
      IsCoveredBy l (weightedPointVec F P L m s v) ∧
      c ⬝ᵥ (weightedPointVec F P L m s v * lineIndicator F P l) = 0 := fun l ↦ by
    obtain ⟨v, hv_ball, hv_mul⟩ := exists_point_mul_weightedPointVec_eq_mul_lineIndicator
      (F := F) (P := P) (L := L) (m := m) (s := s) (t := t) hc_card l
    refine ⟨v, isCoveredBy_weightedPointVec_of_mem_pointBall (hsupp v) hv_ball, ?_⟩
    have hdot_eq : c ⬝ᵥ (weightedPointVec F P L m s v * lineIndicator F P l) =
        c ⬝ᵥ weightedPointVec F P L m s v := by
      rw [dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hp := congrFun hv_mul p
      simp only [Pi.mul_apply] at hp ⊢
      rw [← mul_assoc, ← hp]
    rw [hdot_eq, hall_zero v]
  have hgt := add_one_lt_ncard_support_of_covered (P := P) (L := L) (m := m) (s := s) (t := t)
    hc0 hcov
  omega

private lemma eq_smul_lineIndicator_of_support_eq_line {F P L : Type*} [Field F] [DecidableEq F]
    [Membership P L] [Fintype P] {s t : ℕ} [HasPolygonOrder P L s t] {c : P → F} {l : L}
    (hc : c ∈ polygonCode F P L) (hsup : c.support = {p : P | p ∈ l})
    (hmin : ∀ d ∈ polygonCode F P L, d ≠ 0 → s + 1 ≤ hammingNorm d) :
    ∃ (lam : F), lam ≠ 0 ∧ c = lam • lineIndicator F P l := by
  have hl_card : {p : P | p ∈ l}.ncard = s + 1 :=
    HasPolygonOrder.ncard_pointsOn (s := s) (t := t) l
  obtain ⟨a, ha⟩ :=
    (Set.ncard_pos (HasPolygonOrder.finite_pointsOn_set (s := s) (t := t) l)).mp (by omega)
  have hca : c a ≠ 0 := Function.mem_support.mp (hsup.symm ▸ ha)
  let d : P → F := c - c a • lineIndicator F P l
  have hd_mem : d ∈ polygonCode F P L :=
    (polygonCode F P L).sub_mem hc
      ((polygonCode F P L).smul_mem (c a) (lineIndicator_mem_polygonCode l))
  have hd_sub : d.support ⊆ {p : P | p ∈ l} \ {a} := fun p hp ↦ by
    rw [Function.mem_support] at hp
    change c p - c a * lineIndicator F P l p ≠ 0 at hp
    have hpl : p ∈ l := by
      by_contra hnot
      have hpc : c p = 0 := Function.notMem_support.mp (hsup.symm ▸ hnot)
      rw [hpc, lineIndicator_apply_of_notMem hnot, mul_zero, sub_zero] at hp
      exact hp rfl
    refine ⟨hpl, fun hpa ↦ hp ?_⟩
    rcases hpa with rfl
    rw [lineIndicator_apply_of_mem hpl, mul_one, sub_self]
  have hd_wt : hammingNorm d ≤ s := by
    have hle := Set.ncard_le_ncard hd_sub
      (HasPolygonOrder.finite_pointsOn_set (s := s) (t := t) l).sdiff
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr ha), Set.ncard_singleton, hl_card,
      ncard_support_eq_hammingNorm] at hle
    omega
  have hd0 : d = 0 := by
    by_contra hne
    have := hmin d hd_mem hne
    omega
  exact ⟨c a, hca, sub_eq_zero.mp hd0⟩

end PolygonCodeHelpers

/-! ### Section 2: Minimum Distance and Main Codeword Characterization -/

section MainPolygonCodeTheorems

/-- **Main Theorem (`\label{main}`, `main.tex` lines 808–835)**: in a finite thick generalised
`(2 * m)`-gon (`3 ≤ 2 * m`, hence `1 < m`) of order `(s, t)` with `s ≤ t` over a field `F` where
`altGeomSum F s k ≠ 0` for all `1 ≤ k ≤ m - 1`, the minimum Hamming distance of
`polygonCode F P L` equals `s + 1`. -/
theorem polygonCode_minDist {F P L : Type*} [Field F] [DecidableEq F] [Membership P L]
    [Fintype P] {m s t : ℕ} [IsThickGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    (hst : s ≤ t) (hF : ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → altGeomSum F s k ≠ 0) :
    (polygonCode F P L : Set (P → F)).hammingMinDist = s + 1 := by
  obtain ⟨l₀, hl₀_ne, hl₀_wt⟩ :=
    exists_lineIndicator_weight_eq (F := F) (P := P) (L := L) (m := m) (s := s) (t := t)
  have hupper : (polygonCode F P L : Set (P → F)).hammingMinDist ≤ s + 1 := by
    have hle := Set.hammingMinDist_le_hammingNorm
      (polygonCode F P L).zero_mem (lineIndicator_mem_polygonCode l₀) hl₀_ne
    rwa [hl₀_wt] at hle
  have hmin_ge := add_one_le_hammingNorm_of_polygonCode (F := F) (P := P) (L := L)
    (m := m) (s := s) (t := t) hst hF
  have hlower : s + 1 ≤ (polygonCode F P L : Set (P → F)).hammingMinDist :=
    (Set.le_hammingMinDist_iff_hammingNorm (E := (polygonCode F P L).toAddSubgroup) fun hbot ↦ by
      have hmem : lineIndicator F P l₀ ∈ (polygonCode F P L).toAddSubgroup :=
        lineIndicator_mem_polygonCode l₀
      rw [hbot, AddSubgroup.mem_bot] at hmem
      exact hl₀_ne hmem).mpr hmin_ge
  exact le_antisymm hupper hlower

/-- **Main Theorem (`\label{main}`, `main.tex` lines 808–839)**: in a finite thick generalised
`(2 * m)`-gon (`3 ≤ 2 * m`, hence `1 < m`) of order `(s, t)` with `s ≤ t` over a field `F` where
`altGeomSum F s k ≠ 0` for all `1 ≤ k ≤ m - 1`, the minimum distance of `polygonCode F P L` equals
`s + 1`, every codeword of weight `s + 1` has support forming a distance `d`-trace
`IsDistTrace P L m d c.support` with `1 ≤ d ≤ m - 1` and `s < t → Odd d`, and when `m = 2` and
`s < t` every minimum-weight codeword is a nonzero scalar multiple of a line incidence vector. -/
theorem main_polygonCode_minWeight {F P L : Type*} [Field F] [DecidableEq F] [Membership P L]
    [Fintype P] {m s t : ℕ} [IsThickGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    (hst : s ≤ t) (hF : ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → altGeomSum F s k ≠ 0) :
    (polygonCode F P L : Set (P → F)).hammingMinDist = s + 1 ∧
      ∀ c ∈ polygonCode F P L, hammingNorm c = s + 1 →
        (∃ d : ℕ, 1 ≤ d ∧ d ≤ m - 1 ∧ IsDistTrace P L m d c.support ∧ (s < t → Odd d)) ∧
        (m = 2 → s < t → ∃ (lam : F) (l : L), lam ≠ 0 ∧ c = lam • lineIndicator F P l) := by
  refine ⟨polygonCode_minDist hst hF, fun c hc hwt ↦ ?_⟩
  have hnonvanish := altGeomSum_ne_zero_of_pos hF
  have hsupp : ∀ v : P, Function.support (weightedPointVec F P L m s v) =
      pointBall P L (2 * (m : ℤ) - 2) (Sum.inl v) :=
    support_weightedPointVec_eq hnonvanish
  have hc_card : c.support.ncard = s + 1 := by
    rw [ncard_support_eq_hammingNorm, hwt]
  have hX : IsXBlockingSet P L m c.support :=
    isXBlockingSet_support_of_minWeight hst hc hc_card hsupp
  obtain ⟨d, htrace, hodd⟩ := (distanceTraces_of_isXBlockingSet hst hX).2 hc_card
  obtain ⟨hd1, hdm, ⟨p₀, hp₀⟩, x, y, hopp, hsup_eq⟩ := isDistTrace_iff.mp htrace
  have hm2 : 2 ≤ m := IsWeakGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  have hd_lt : d ≤ m - 1 := by
    rcases lt_or_eq_of_le hdm with hlt | rfl
    · omega
    · exfalso
      rcases (by omega : d = 2 ∨ d = 3 ∨ d = 4 ∨ 5 ≤ d) with rfl | rfl | rfl | hd5
      · exact contradict_m_eq_two_uncond hst hF hc hc_card htrace hX hodd
      · exact contradict_m_eq_three_uncond hst hF hc hc_card htrace hX
      · rcases eq_or_lt_of_le hst with hst_eq | hlt
        · let _ := IsThickGeneralizedPolygon.toIsGeneralizedPolygon (P := P) (L := L) (n := 2 * 4)
          have hs2 : 2 ≤ s :=
            HasPolygonOrder.two_le_left (P := P) (L := L) (n := 2 * 4) (s := s) (t := t)
          have ht2 : 2 ≤ t :=
            HasPolygonOrder.two_le_right (P := P) (L := L) (n := 2 * 4) (s := s) (t := t)
          rcases feitHigman_weak (P := P) (L := L) (n := 2 * 4) (s := s) (t := t) with
            ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, hsq⟩ | ⟨_, _⟩ <;> try omega
          obtain ⟨r, hr⟩ := hsq (by omega) (by omega)
          rw [← hst_eq] at hr
          exact not_two_mul_sq_eq_sq s r (by omega) (by linarith)
        · exact absurd (hodd hlt) (by decide)
      · rcases higman_haemersRoos_thick (P := P) (L := L) (n := 2 * d) (s := s) (t := t)
            (by omega) with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  refine ⟨⟨d, hd1, hd_lt, htrace, hodd⟩, fun hm2 hst_lt ↦ ?_⟩
  have hd_eq1 : d = 1 := by
    obtain ⟨k, hk⟩ := hodd hst_lt
    omega
  subst hd_eq1
  have hp₀_sp := (mem_distTrace_iff.mp (hsup_eq ▸ hp₀)).1
  have hx_inr : ∃ l : L, x = Sum.inr l := by
    rcases x with x₀ | l
    · exfalso
      rw [pointSphere_eq_empty_of_odd x₀ ⟨0, by omega⟩] at hp₀_sp
      exact Set.notMem_empty p₀ hp₀_sp
    · exact ⟨l, rfl⟩
  obtain ⟨l, rfl⟩ := hx_inr
  have hsub_l : c.support ⊆ {p : P | p ∈ l} := fun p hp ↦ by
    have hp_sp := (mem_distTrace_iff.mp (hsup_eq ▸ hp)).1
    rwa [show ((1 : ℕ) : ℤ) = 1 by rfl, pointSphere_one_inr] at hp_sp
  have hsup_l : c.support = {p : P | p ∈ l} :=
    Set.eq_of_subset_of_ncard_le hsub_l
      (by rw [hc_card, HasPolygonOrder.ncard_pointsOn (s := s) (t := t) l])
      (HasPolygonOrder.finite_pointsOn_set (s := s) (t := t) l)
  obtain ⟨lam, hlam, hc_eq⟩ := eq_smul_lineIndicator_of_support_eq_line (s := s) (t := t)
    hc hsup_l (add_one_le_hammingNorm_of_polygonCode (m := m) (s := s) (t := t) hst hF)
  exact ⟨lam, l, hlam, hc_eq⟩

end MainPolygonCodeTheorems

end Papers.arxiv_2511_07697

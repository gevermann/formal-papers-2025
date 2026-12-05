module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Brooks, Mary Jenkins, Samuel
   Liechty, Kaden Parker, Katherine Perez, Dallin Robison, Eli Sampson, Matthew G. Wilson,
   "Using Real-Variable Techniques to Study Zeros of Complex-Valued Harmonic Functions",
   arXiv:2506.14966 (v1), https://arxiv.org/abs/2506.14966. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14966.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Positive Real Zeros of Radial Functions

Section 3 of Brooks et al., *Using Real-Variable Techniques to Study Zeros of Complex-Valued
Harmonic Functions* (`arXiv:2506.14966v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Covers all ten radial-zero lemmas (`\label{degposlemma}`
through `\label{lemma: k neg, j even, alpha pos}`), critical parameter APIs (`posCritParam`,
`negCritParam`), per-ray finiteness, `Set.ncard`, `MonotoneOn`, and `AntitoneOn`.
-/

public section

namespace Papers.arxiv_2506_14966

/-! ### Private counting, IVT, monotonicity, and unimodal helpers -/

private abbrev Zero0 (m : ℕ) (k : ℤ) (j : ℕ) (c α : ℝ) : Prop :=
  (∀ r > 0, radialFunc m k j c α r ≠ 0) ∧ radialPosZeroSet m k j c α = ∅ ∧
    (radialPosZeroSet m k j c α).Finite ∧ (radialPosZeroSet m k j c α).ncard = 0
private abbrev Zero1 (m : ℕ) (k : ℤ) (j : ℕ) (c α : ℝ) : Prop :=
  (∃! r : ℝ, 0 < r ∧ radialFunc m k j c α r = 0) ∧
    (radialPosZeroSet m k j c α).Finite ∧ (radialPosZeroSet m k j c α).ncard = 1
private abbrev Zero2 (m : ℕ) (k : ℤ) (j : ℕ) (c α : ℝ) : Prop :=
  (∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧ ∀ r > 0, radialFunc m k j c α r = 0 ↔ r = r₁ ∨ r = r₂) ∧
    (radialPosZeroSet m k j c α).Finite ∧ (radialPosZeroSet m k j c α).ncard = 2

private lemma empty_and_ncard {m : ℕ} {k : ℤ} {j : ℕ} {c α : ℝ}
    (h : ∀ r > 0, radialFunc m k j c α r ≠ 0) : Zero0 m k j c α := by
  have he : radialPosZeroSet m k j c α = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun r hr ↦
    have hr' := mem_radialPosZeroSet_iff.mp hr; h r hr'.1 hr'.2
  exact ⟨h, he, he ▸ Set.finite_empty, he ▸ Set.ncard_empty ℝ⟩
private lemma finite_ncard_one {m : ℕ} {k : ℤ} {j : ℕ} {c α : ℝ}
    (h : ∃! r : ℝ, 0 < r ∧ radialFunc m k j c α r = 0) : Zero1 m k j c α := by
  obtain ⟨r₀, hr₀, hu⟩ := h
  have hs : radialPosZeroSet m k j c α = {r₀} := Set.ext fun r ↦
    ⟨fun hr ↦ hu r (mem_radialPosZeroSet_iff.mp hr), fun hr ↦ hr ▸ mem_radialPosZeroSet_iff.mpr hr₀⟩
  exact ⟨⟨r₀, hr₀, hu⟩, hs ▸ Set.finite_singleton r₀, hs ▸ Set.ncard_singleton r₀⟩
private lemma finite_ncard_two {m : ℕ} {k : ℤ} {j : ℕ} {c α : ℝ}
    (h : ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧
      ∀ r > 0, radialFunc m k j c α r = 0 ↔ r = r₁ ∨ r = r₂) : Zero2 m k j c α := by
  obtain ⟨r₁, r₂, hr₁, hr₁₂, hiff⟩ := h
  have hs : radialPosZeroSet m k j c α = {r₁, r₂} := by
    ext r; simp only [mem_radialPosZeroSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hr, hz⟩ ↦ (hiff r hr).mp hz, fun h12 ↦ ?_⟩
    rcases h12 with rfl | rfl
    exacts [⟨hr₁, (hiff _ hr₁).mpr (Or.inl rfl)⟩,
      ⟨hr₁.trans hr₁₂, (hiff _ (hr₁.trans hr₁₂)).mpr (Or.inr rfl)⟩]
  exact ⟨⟨r₁, r₂, hr₁, hr₁₂, hiff⟩, hs ▸ (Set.finite_singleton r₂).insert r₁,
    hs ▸ Set.ncard_pair hr₁₂.ne⟩
private lemma radial_existsUnique_of_ivt {m : ℕ} {k : ℤ} {j : ℕ} {c α R : ℝ} (P : ℝ → ℝ)
    (hR : 0 ≤ R) (hcont : ContinuousOn P (Set.Icc 0 R))
    (hivp : (P 0 < 0 ∧ 0 < P R) ∨ (P R < 0 ∧ 0 < P 0))
    (hFP : ∀ r > 0, radialFunc m k j c α r = 0 ↔ P r = 0)
    (hinj : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → 0 < r₂ →
      radialFunc m k j c α r₁ = 0 → radialFunc m k j c α r₂ = 0 → r₁ = r₂) : Zero1 m k j c α := by
  obtain ⟨r₀, hm, he, hP0⟩ : ∃ r₀ ∈ Set.Icc 0 R, P r₀ = 0 ∧ P 0 ≠ 0 := by
    rcases hivp with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · have ⟨r₀, hm, he⟩ := intermediate_value_Icc hR hcont ⟨h0.le, h1.le⟩; exact ⟨r₀, hm, he, h0.ne⟩
    · have ⟨r₀, hm, he⟩ := intermediate_value_Icc' hR hcont ⟨h1.le, h0.le⟩
      exact ⟨r₀, hm, he, h0.ne'⟩
  have hr₀ : 0 < r₀ := lt_of_le_of_ne hm.1 fun h0 ↦ hP0 (h0 ▸ he)
  exact finite_ncard_one
    ⟨r₀, ⟨hr₀, (hFP r₀ hr₀).mpr he⟩, fun r ⟨hr, hz⟩ ↦ hinj hr hr₀ hz ((hFP r₀ hr₀).mpr he)⟩
private lemma strictMonoOn_pow_sub_inv {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {b : ℝ} (hb : 0 < b) :
    StrictMonoOn (fun r : ℝ ↦ r ^ p - b * (r ^ q)⁻¹) (Set.Ioi 0) := fun _ hr₁ _ _ h ↦ by
  have h1 := pow_lt_pow_left₀ h (Set.mem_Ioi.mp hr₁).le hp.ne'
  have h2 := inv_strictAnti₀ (pow_pos hr₁ q) (pow_lt_pow_left₀ h (Set.mem_Ioi.mp hr₁).le hq.ne')
  nlinarith
private lemma rpow_one_div_nat_pow {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 0 < m) :
    (x ^ (1 / (m : ℝ))) ^ m = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hm.ne'), Real.rpow_one]
private lemma two_mul_pow_comm (c α : ℝ) (m : ℕ) : (2 * c * α) ^ m = c ^ m * (2 * α) ^ m := by
  rw [← mul_pow]; congr 1; ring

private lemma unimodal_bowl_summary {m : ℕ} {k : ℤ} {j : ℕ} {α c₀ r₀ : ℝ} {h L : ℝ → ℝ}
    {S0 S2 : Set ℝ} (hr₀ : 0 < r₀) (hc₀ : L c₀ = h r₀)
    (hiff : ∀ c {r : ℝ}, 0 < r → (radialFunc m k j c α r = 0 ↔ h r = L c))
    (hanti : StrictAntiOn h (Set.Ioc 0 r₀)) (hmono : StrictMonoOn h (Set.Ici r₀))
    (h0 : ∀ c ∈ S0, L c < h r₀)
    (h2 : ∀ c ∈ S2, h r₀ < L c ∧ ∃ a b, 0 ≤ a ∧ a < r₀ ∧ r₀ < b ∧
      ContinuousOn h (Set.Icc a r₀) ∧ ContinuousOn h (Set.Icc r₀ b) ∧ L c < h a ∧ L c < h b) :
    (∀ c ∈ S0, Zero0 m k j c α) ∧ Zero1 m k j c₀ α ∧ (∀ c ∈ S2, Zero2 m k j c α) := by
  have hmin : ∀ {r : ℝ}, 0 < r → h r₀ ≤ h r ∧ (h r = h r₀ ↔ r = r₀) := fun {r} hr ↦ by
    rcases lt_trichotomy r r₀ with hlt | rfl | hgt
    · have h' := hanti ⟨hr, hlt.le⟩ ⟨hr₀, le_rfl⟩ hlt
      exact ⟨h'.le, ⟨fun e ↦ absurd e h'.ne', fun e ↦ absurd e hlt.ne⟩⟩
    · exact ⟨le_rfl, by simp⟩
    · have h' := hmono (Set.mem_Ici.mpr le_rfl) hgt.le hgt
      exact ⟨h'.le, ⟨fun e ↦ absurd e h'.ne', fun e ↦ absurd e hgt.ne'⟩⟩
  refine ⟨fun c hc ↦ empty_and_ncard fun r hr hz ↦ by
      linarith [(hiff c hr).mp hz, (hmin hr).1, h0 c hc],
    finite_ncard_one ⟨r₀, ⟨hr₀, (hiff _ hr₀).mpr hc₀.symm⟩, fun r ⟨hr, hz⟩ ↦
      ((hmin hr).2).mp (by rwa [hiff _ hr, hc₀] at hz)⟩, fun c hc ↦ ?_⟩
  obtain ⟨hgt, a, b, ha0, har₀, hr₀b, hc1, hc2, hha, hhb⟩ := h2 c hc
  obtain ⟨r₁, hm1, he1⟩ := intermediate_value_Icc' har₀.le hc1 ⟨hgt.le, hha.le⟩
  obtain ⟨r₂, hm2, he2⟩ := intermediate_value_Icc hr₀b.le hc2 ⟨hgt.le, hhb.le⟩
  have hr₁ : 0 < r₁ := ha0.trans_lt (lt_of_le_of_ne hm1.1 fun e ↦ hha.ne (e ▸ he1).symm)
  have hr₁₀ : r₁ < r₀ := lt_of_le_of_ne hm1.2 fun e ↦ hgt.ne (e ▸ he1)
  have hr₀₂ : r₀ < r₂ := lt_of_le_of_ne hm2.1 fun e ↦ hgt.ne (e.symm ▸ he2)
  exact finite_ncard_two ⟨r₁, r₂, hr₁, hr₁₀.trans hr₀₂, fun r hr ↦ by
    rw [hiff c hr]
    refine ⟨fun hz ↦ ?_, fun h12 ↦ by rcases h12 with rfl | rfl; exacts [he1, he2]⟩
    rcases le_or_gt r r₀ with hle | hgt'
    exacts [Or.inl (hanti.injOn ⟨hr, hle⟩ ⟨hr₁, hr₁₀.le⟩ (hz.trans he1.symm)),
      Or.inr (hmono.injOn hgt'.le hr₀₂.le (hz.trans he2.symm))]⟩

private lemma unimodal_arch_summary {m : ℕ} {k : ℤ} {j : ℕ} {α c₀ r₀ : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hr₀ : 0 < r₀) (hr₀_lt : r₀ < 1) (hc₀ : 2 * c₀ * α = g r₀)
    (hiff : ∀ c {r : ℝ}, 0 < r → (radialFunc m k j c α r = 0 ↔ g r = 2 * c * α))
    (hg : Continuous g) (hg0 : g 0 = 0) (hg1 : g 1 = 0)
    (hmono : StrictMonoOn g (Set.Icc 0 r₀)) (hanti : StrictAntiOn g (Set.Ici r₀)) :
    (∀ c ∈ Set.Ioo 0 c₀, Zero2 m k j c α) ∧ Zero1 m k j c₀ α ∧ (∀ c > c₀, Zero0 m k j c α) := by
  have hall := unimodal_bowl_summary (S0 := Set.Ioi c₀) (S2 := Set.Ioo 0 c₀)
    (h := fun r ↦ -g r) (L := fun c ↦ -(2 * c * α)) hr₀ (congr_arg Neg.neg hc₀)
    (fun c {r} hr ↦ (hiff c hr).trans neg_inj.symm)
    (fun _ ha _ hb hab ↦ neg_lt_neg (hmono ⟨ha.1.le, ha.2⟩ ⟨hb.1.le, hb.2⟩ hab))
    (fun _ ha _ hb hab ↦ neg_lt_neg (hanti ha hb hab))
    (fun _ hc ↦ by rw [← hc₀]; nlinarith [Set.mem_Ioi.mp hc]) fun c hc ↦
      ⟨by rw [← hc₀]; nlinarith [hc.2], 0, 1, le_rfl, hr₀, hr₀_lt,
        hg.neg.continuousOn, hg.neg.continuousOn,
        by rw [hg0]; nlinarith [hc.1], by rw [hg1]; nlinarith [hc.1]⟩
  exact ⟨hall.2.2, hall.2.1, hall.1⟩

private lemma const_mono {f : ℝ → ℕ} {a : ℕ} (h : ∀ c > 0, f c = a) : MonotoneOn f (Set.Ioi 0) :=
  fun _ h₁ _ h₂ _ ↦ by rw [h _ h₁, h _ h₂]
private lemma const_anti {f : ℝ → ℕ} {a : ℕ} (h : ∀ c > 0, f c = a) : AntitoneOn f (Set.Ioi 0) :=
  fun _ h₁ _ h₂ _ ↦ by rw [h _ h₁, h _ h₂]

/-! ### Degenerate case `α = 0` -/

/-- For even `j`, `α = 0`, and `0 < m`, `radialFunc m k j c α` has a unique positive zero (`1`). -/
theorem existsUnique_pos_zero_of_even_of_alpha_eq_zero {m : ℕ} (hm : 0 < m) (k : ℤ)
    {j : ℕ} (hj : Even j) {α : ℝ} (hα : α = 0) :
    ∀ c > 0, (∃! r : ℝ, 0 < r ∧ radialFunc m k j c α r = 0) ∧
      (radialPosZeroSet m k j c α).Finite ∧ (radialPosZeroSet m k j c α).ncard = 1 := fun _ _ ↦
  finite_ncard_one ⟨1, by simp [hj.neg_one_pow, hα], fun r ⟨hr, hz⟩ ↦ by
    simp only [radialFunc_apply, hj.neg_one_pow, hα, mul_zero, zero_mul, add_zero, one_mul,
      sub_eq_zero] at hz
    exact (pow_left_inj₀ hr.le zero_le_one hm.ne').mp (by simpa using hz)⟩

/-- For odd `j` and `α = 0`, `radialFunc m k j c α` has no positive real zeros for `c > 0`. -/
theorem radialPosZeroSet_eq_empty_of_odd_of_alpha_eq_zero (m : ℕ) (k : ℤ)
    {j : ℕ} (hj : Odd j) {α : ℝ} (hα : α = 0) :
    ∀ c > 0, (∀ r > 0, radialFunc m k j c α r ≠ 0) ∧ radialPosZeroSet m k j c α = ∅ ∧
      (radialPosZeroSet m k j c α).Finite ∧ (radialPosZeroSet m k j c α).ncard = 0 := fun _ _ ↦
  empty_and_ncard fun r hr ↦ by
    have := pow_pos hr m
    simp only [radialFunc_apply, hj.neg_one_pow, hα, mul_zero, zero_mul, add_zero]; linarith

/-! ### Positive `k` -/

/-- For `k > 0`, even `j`, `α > 0`, and `0 < m`, `radialFunc` has a unique positive real zero. -/
theorem existsUnique_pos_zero_of_pos_of_even_of_alpha_pos {m : ℕ} (hm : 0 < m)
    {k : ℤ} (hk : 0 < k) {j : ℕ} (hj : Even j) {α : ℝ} (hα : 0 < α) :
    ∀ c > 0, (∃! r : ℝ, 0 < r ∧ radialFunc m k j c α r = 0) ∧
      (radialPosZeroSet m k j c α).Finite ∧ (radialPosZeroSet m k j c α).ncard = 1 := by
  intro c hc; let kn : ℕ := k.toNat
  have hkn : (kn : ℤ) = k := Int.toNat_of_nonneg hk.le
  have hkn_pos : 0 < kn := by omega
  let P : ℝ → ℝ := fun r ↦ r ^ m + 2 * c * α * r ^ kn - 1
  have hP : ∀ r, radialFunc m k j c α r = P r := fun _ ↦ by
    simp [radialFunc_apply, hj.neg_one_pow, ← hkn, P]
  have hmono : StrictMonoOn P (Set.Ioi 0) := fun _ hr₁ _ _ h ↦ by
    have h1 := pow_lt_pow_left₀ h (Set.mem_Ioi.mp hr₁).le hm.ne'
    have h2 := pow_lt_pow_left₀ h (Set.mem_Ioi.mp hr₁).le hkn_pos.ne'
    have : 0 < 2 * c * α := by positivity
    dsimp [P]; nlinarith
  exact radial_existsUnique_of_ivt P zero_le_one (by dsimp [P]; fun_prop)
    (Or.inl ⟨by simp [P, zero_pow hm.ne', zero_pow hkn_pos.ne'],
      by simp only [P, one_pow, mul_one]; linarith [mul_pos hc hα]⟩) (fun _ _ ↦ by rw [hP])
    (fun hr₁ hr₂ h1 h2 ↦ hmono.injOn hr₁ hr₂ (by rw [← hP, h1, ← hP]; exact h2.symm))

/-- For `k > 0`, odd `j`, and `α < 0`, `radialFunc` has no positive real zeros for `c > 0`. -/
theorem radialPosZeroSet_eq_empty_of_pos_of_odd_of_alpha_neg (m : ℕ) {k : ℤ} (hk : 0 < k)
    {j : ℕ} (hj : Odd j) {α : ℝ} (hα : α < 0) :
    ∀ c > 0, (∀ r > 0, radialFunc m k j c α r ≠ 0) ∧ radialPosZeroSet m k j c α = ∅ ∧
      (radialPosZeroSet m k j c α).Finite ∧ (radialPosZeroSet m k j c α).ncard = 0 := fun c hc ↦
  empty_and_ncard fun r hr ↦ by
    have hkn : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk.le
    have := pow_pos hr m
    have := mul_neg_of_neg_of_pos (by nlinarith : 2 * c * α < 0) (pow_pos hr k.toNat)
    rw [radialFunc_apply, hj.neg_one_pow, ← hkn, zpow_natCast]; linarith

/-- For `0 < k < m`, even `j`, and `α < 0`, `radialFunc` has a unique positive real zero. -/
theorem existsUnique_pos_zero_of_pos_of_even_of_alpha_neg {m : ℕ} {k : ℤ}
    (hk : 0 < k) (hkm : k < m) {j : ℕ} (hj : Even j) {α : ℝ} (hα : α < 0) :
    ∀ c > 0, (∃! r : ℝ, 0 < r ∧ radialFunc m k j c α r = 0) ∧
      (radialPosZeroSet m k j c α).Finite ∧ (radialPosZeroSet m k j c α).ncard = 1 := by
  intro c hc; let kn : ℕ := k.toNat
  have hkn : (kn : ℤ) = k := Int.toNat_of_nonneg hk.le
  have hkn_pos : 0 < kn := by omega
  have hkn_lt : kn < m := by omega
  let P : ℝ → ℝ := fun r ↦ r ^ m + 2 * c * α * r ^ kn - 1
  have hP : ∀ r, radialFunc m k j c α r = P r := fun _ ↦ by
    simp [radialFunc_apply, hj.neg_one_pow, ← hkn, P]
  have hφ := strictMonoOn_pow_sub_inv (Nat.sub_pos_of_lt hkn_lt) hkn_pos zero_lt_one
  have hP_iff : ∀ r > 0, P r = 0 ↔ r ^ (m - kn) - 1 * (r ^ kn)⁻¹ = -2 * c * α := fun r hr ↦ by
    have hrk : r ^ kn ≠ 0 := pow_ne_zero kn hr.ne'
    have hrm : r ^ m = r ^ (m - kn) * r ^ kn := by rw [← pow_add, Nat.sub_add_cancel hkn_lt.le]
    dsimp [P]; rw [hrm]
    exact ⟨fun h ↦ by field_simp [hrk]; linarith, fun h ↦ by field_simp [hrk] at h; linarith⟩
  let R : ℝ := 2 - 2 * c * α; have hca : 2 * c * α < 0 := mul_neg_of_pos_of_neg (by positivity) hα
  have hR : 1 < R := by dsimp [R]; linarith
  have hPR : 0 < P R := by
    have h1 := pow_le_pow_right₀ hR.le hkn_lt; have h2 : 1 ≤ R ^ kn := one_le_pow₀ hR.le
    rw [pow_succ] at h1; dsimp [P, R] at h1 ⊢; nlinarith
  exact radial_existsUnique_of_ivt P (R := R) (by linarith) (by dsimp [P]; fun_prop)
    (Or.inl ⟨by simp [P, zero_pow (hkn_pos.trans hkn_lt).ne', zero_pow hkn_pos.ne'], hPR⟩)
    (fun _ _ ↦ by rw [hP]) (fun hr₁ hr₂ h1 h2 ↦ hφ.injOn hr₁ hr₂ <| by
      rw [hP, hP_iff _ hr₁] at h1; rw [hP, hP_iff _ hr₂] at h2; exact h1.trans h2.symm)

/-- When `0 < k < m` and `0 < α`, `posCritParam m k α` is strictly positive. -/
lemma posCritParam_pos {m k : ℕ} (hk : 0 < k) (hkm : k < m) {α : ℝ} (hα : 0 < α) :
    0 < posCritParam m k α := by
  have := Real.rpow_pos_of_pos (div_pos (Nat.cast_pos.mpr hk)
    (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkm))) (1 / (m : ℝ))
  rw [posCritParam_def]; positivity

/-- Rational-power identity for `(posCritParam m k α) ^ m`, eliminating fractional exponents. -/
lemma posCritParam_pow {m k : ℕ} (hk : 0 < k) (hkm : k < m) {α : ℝ} (hα : 0 < α) :
    (posCritParam m k α) ^ m =
      (m : ℝ) ^ m / ((2 * α) ^ m * (k : ℝ) ^ k * ((m - k : ℕ) : ℝ) ^ (m - k)) := by
  let d : ℕ := m - k; have hdk : d + k = m := Nat.sub_add_cancel hkm.le
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkm)
  let r₀ : ℝ := ((k : ℝ) / (d : ℝ)) ^ (1 / (m : ℝ))
  have hr₀ : 0 < r₀ := Real.rpow_pos_of_pos (div_pos hk' hd') _
  have hr₀m : r₀ ^ m = (k : ℝ) / (d : ℝ) := rpow_one_div_nat_pow (div_pos hk' hd').le (hk.trans hkm)
  have hnum : (r₀ ^ d + (r₀ ^ k)⁻¹) ^ m = (m : ℝ) ^ m / ((k : ℝ) ^ k * (d : ℝ) ^ d) := by
    have hpm : (r₀ ^ d + (r₀ ^ k)⁻¹) ^ m * (r₀ ^ k) ^ m = ((m : ℝ) / (d : ℝ)) ^ m := by
      rw [← mul_pow, add_mul, ← pow_add, inv_mul_cancel₀ (pow_ne_zero k hr₀.ne'), hdk, hr₀m,
        show (m : ℝ) = (d : ℝ) + (k : ℝ) by exact_mod_cast hdk.symm]; congr 1
      field_simp [hd'.ne']; ring
    rw [show (r₀ ^ k) ^ m = (k : ℝ) ^ k / (d : ℝ) ^ k by
        rw [← pow_mul, mul_comm k m, pow_mul, hr₀m, div_pow],
      div_pow, show (d : ℝ) ^ m = (d : ℝ) ^ d * (d : ℝ) ^ k by rw [← pow_add, hdk]] at hpm
    field_simp [pow_ne_zero k hk'.ne', pow_ne_zero d hd'.ne', pow_ne_zero k hd'.ne'] at hpm ⊢
    linarith
  rw [show posCritParam m k α = (r₀ ^ d + (r₀ ^ k)⁻¹) / (2 * α) from posCritParam_def m k α,
    div_pow, hnum]; dsimp only [d] at hk' hd' ⊢
  field_simp [pow_ne_zero m (by positivity : 2 * α ≠ 0), pow_ne_zero k hk'.ne',
    pow_ne_zero (m - k) hd'.ne']

/-- Characterization of `c < posCritParam m k α` for `c > 0` by integer-exponent inequalities. -/
lemma lt_posCritParam_iff {m k : ℕ} (hk : 0 < k) (hkm : k < m) {α c : ℝ}
    (hα : 0 < α) (hc : 0 < c) : c < posCritParam m k α ↔
      (2 * c * α) ^ m * (k : ℝ) ^ k * ((m - k : ℕ) : ℝ) ^ (m - k) < (m : ℝ) ^ m := by
  have : (0 : ℝ) < (m - k : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkm)
  have : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [← pow_lt_pow_iff_left₀ hc.le (posCritParam_pos hk hkm hα).le (hk.trans hkm).ne',
    posCritParam_pow hk hkm hα, lt_div_iff₀ (by positivity), two_mul_pow_comm]; ring_nf

/-- Characterization of `posCritParam m k α < c` for `c > 0` by integer-exponent inequalities. -/
lemma posCritParam_lt_iff {m k : ℕ} (hk : 0 < k) (hkm : k < m) {α c : ℝ}
    (hα : 0 < α) (hc : 0 < c) : posCritParam m k α < c ↔
      (m : ℝ) ^ m < (2 * c * α) ^ m * (k : ℝ) ^ k * ((m - k : ℕ) : ℝ) ^ (m - k) := by
  have : (0 : ℝ) < (m - k : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkm)
  have : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [← pow_lt_pow_iff_left₀ (posCritParam_pos hk hkm hα).le hc.le (hk.trans hkm).ne',
    posCritParam_pow hk hkm hα, div_lt_iff₀ (by positivity), two_mul_pow_comm]; ring_nf

/-- Positive-real zero classification of `radialFunc` for `0 < k < m`, odd `j`, `α > 0`. -/
theorem pos_zeros_of_natCast_of_odd_of_alpha_pos {m k j : ℕ} (hk : 0 < k) (hkm : k < m)
    (hj : Odd j) {α : ℝ} (hα : 0 < α) :
    (∀ c ∈ Set.Ioo 0 (posCritParam m k α), (∀ r > 0, radialFunc m (k : ℤ) j c α r ≠ 0) ∧
      radialPosZeroSet m (k : ℤ) j c α = ∅ ∧ (radialPosZeroSet m (k : ℤ) j c α).Finite ∧
      (radialPosZeroSet m (k : ℤ) j c α).ncard = 0) ∧
    ((∃! r : ℝ, 0 < r ∧ radialFunc m (k : ℤ) j (posCritParam m k α) α r = 0) ∧
      (radialPosZeroSet m (k : ℤ) j (posCritParam m k α) α).Finite ∧
      (radialPosZeroSet m (k : ℤ) j (posCritParam m k α) α).ncard = 1) ∧
    (∀ c > posCritParam m k α, (∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧
        ∀ r > 0, radialFunc m (k : ℤ) j c α r = 0 ↔ r = r₁ ∨ r = r₂) ∧
      (radialPosZeroSet m (k : ℤ) j c α).Finite ∧
      (radialPosZeroSet m (k : ℤ) j c α).ncard = 2) := by
  let d : ℕ := m - k; have hd : 0 < d := Nat.sub_pos_of_lt hkm; have hm : 0 < m := hk.trans hkm
  have hdk : d + k = m := Nat.sub_add_cancel hkm.le
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk; have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let h : ℝ → ℝ := fun r ↦ r ^ d + (r ^ k)⁻¹; let r₀ : ℝ := ((k : ℝ) / (d : ℝ)) ^ (1 / (m : ℝ))
  have hr₀ : 0 < r₀ := Real.rpow_pos_of_pos (div_pos hk' hd') _
  have hr₀m : r₀ ^ m = (k : ℝ) / (d : ℝ) := rpow_one_div_nat_pow (div_pos hk' hd').le hm
  have hderiv : ∀ {r : ℝ}, 0 < r → deriv h r * r ^ (k + 1) = (d : ℝ) * r ^ m - (k : ℝ) :=
    fun {r} hr ↦ by
      have hds : HasDerivAt h ((d : ℝ) * r ^ (d - 1) + -((k : ℝ) * r ^ (k - 1)) / (r ^ k) ^ 2) r :=
        (hasDerivAt_pow d r).add ((hasDerivAt_pow k r).inv (pow_ne_zero k hr.ne'))
      rw [hds.deriv, add_mul, mul_assoc (d : ℝ),
        show r ^ (d - 1) * r ^ (k + 1) = r ^ m by rw [← pow_add]; congr 1; omega,
        show -((k : ℝ) * r ^ (k - 1)) / (r ^ k) ^ 2 * r ^ (k + 1) =
          -(k : ℝ) * (r ^ (k - 1) * r ^ (k + 1)) / (r ^ k) ^ 2 by ring,
        show r ^ (k - 1) * r ^ (k + 1) = (r ^ k) ^ 2 by rw [← pow_add, ← pow_mul]; congr 1; omega,
        mul_div_cancel_right₀ _ (pow_ne_zero 2 (pow_ne_zero k hr.ne'))]; ring
  have hcont : ∀ {s : Set ℝ}, s ⊆ Set.Ioi 0 → ContinuousOn h s := fun hs ↦ (continuousOn_pow d).add
    ((continuousOn_pow k).inv₀ fun _ hr ↦ pow_ne_zero k (Set.mem_Ioi.mp (hs hr)).ne')
  have hc₀ : 2 * posCritParam m k α * α = h r₀ := by
    rw [show posCritParam m k α = h r₀ / (2 * α) from posCritParam_def m k α]; field_simp [hα.ne']
  refine unimodal_bowl_summary (S0 := Set.Ioo 0 (posCritParam m k α))
    (S2 := Set.Ioi (posCritParam m k α)) (L := fun c ↦ 2 * c * α) hr₀ hc₀
    (fun c {r} hr ↦ by
      have hrk : r ^ k ≠ 0 := pow_ne_zero k hr.ne'
      rw [radialFunc_apply, hj.neg_one_pow, zpow_natCast,
        show r ^ m = r ^ d * r ^ k by rw [← pow_add, hdk]]; dsimp [h]
      exact ⟨fun e ↦ by field_simp [hrk]; linarith, fun e ↦ by field_simp [hrk] at e; linarith⟩)
    (strictAntiOn_of_deriv_neg (convex_Ioc 0 r₀) (hcont fun _ hr ↦ hr.1) fun r hr ↦ by
      rw [interior_Ioc] at hr; have hrm := pow_lt_pow_left₀ hr.2 hr.1.le hm.ne'
      rw [hr₀m, lt_div_iff₀ hd'] at hrm
      exact neg_of_mul_neg_left (by rw [hderiv hr.1]; linarith) (pow_pos hr.1 (k + 1)).le)
    (strictMonoOn_of_deriv_pos (convex_Ici r₀) (hcont fun _ hr ↦ hr₀.trans_le hr) fun r hr ↦ by
      rw [interior_Ici] at hr; have hrm := pow_lt_pow_left₀ hr hr₀.le hm.ne'
      rw [hr₀m, div_lt_iff₀ hd'] at hrm
      exact pos_of_mul_pos_left (by rw [hderiv (hr₀.trans hr)]; linarith)
        (pow_pos (hr₀.trans hr) (k + 1)).le)
    (fun _ hc ↦ by rw [← hc₀]; nlinarith [hc.2]) fun c hc ↦ ?_
  have hgt : h r₀ < 2 * c * α := by rw [← hc₀]; nlinarith [Set.mem_Ioi.mp hc]
  have hy : 0 < 2 * c * α := lt_trans (by dsimp [h]; positivity) hgt
  let a : ℝ := min (r₀ / 2) (min 1 ((2 * c * α + 1)⁻¹)); let b : ℝ := max (r₀ + 1) (2 * c * α + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have h1 : a ≤ r₀ / 2 := min_le_left _ _; have h2 : r₀ + 1 ≤ b := le_max_left _ _
  have h3 : 2 * c * α + 1 ≤ b := le_max_right _ _
  refine ⟨hgt, a, b, ha.le, by linarith, by linarith, hcont fun _ hr ↦ ha.trans_le hr.1,
    hcont fun _ hr ↦ hr₀.trans_le hr.1, ?_, ?_⟩
  · have := inv_anti₀ (pow_pos ha k) (show a ^ k ≤ a by
      simpa using pow_le_pow_of_le_one ha.le ((min_le_right _ _).trans (min_le_left _ _)) hk)
    have : 2 * c * α + 1 ≤ a⁻¹ := by
      simpa using inv_anti₀ ha ((min_le_right _ _).trans (min_le_right _ _))
    have := pow_pos ha d; dsimp [h]; linarith
  · have : b ≤ b ^ d := by simpa using pow_le_pow_right₀ (by linarith) hd
    have := inv_pos.mpr (pow_pos (by linarith : 0 < b) k); dsimp [h]; linarith

/-- Existential threshold statement for `0 < k < m`, odd `j`, and `α > 0`. -/
theorem exists_crit_pos_of_odd_of_alpha_pos {m : ℕ} {k : ℤ} (hk : 0 < k) (hkm : k < m)
    {j : ℕ} (hj : Odd j) {α : ℝ} (hα : 0 < α) :
    ∃ c₀ > 0, (∀ c ∈ Set.Ioo 0 c₀, (∀ r > 0, radialFunc m k j c α r ≠ 0) ∧
        radialPosZeroSet m k j c α = ∅ ∧ (radialPosZeroSet m k j c α).Finite ∧
        (radialPosZeroSet m k j c α).ncard = 0) ∧
      ((∃! r : ℝ, 0 < r ∧ radialFunc m k j c₀ α r = 0) ∧
        (radialPosZeroSet m k j c₀ α).Finite ∧ (radialPosZeroSet m k j c₀ α).ncard = 1) ∧
      (∀ c > c₀, (∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧
          ∀ r > 0, radialFunc m k j c α r = 0 ↔ r = r₁ ∨ r = r₂) ∧
        (radialPosZeroSet m k j c α).Finite ∧ (radialPosZeroSet m k j c α).ncard = 2) := by
  let kn : ℕ := k.toNat
  have hkn : (kn : ℤ) = k := Int.toNat_of_nonneg hk.le
  refine ⟨posCritParam m kn α, posCritParam_pos (by omega) (by omega) hα, ?_⟩
  rw [← hkn]; exact pos_zeros_of_natCast_of_odd_of_alpha_pos (by omega) (by omega) hj hα

/-! ### Negative `k` -/

/-- For `k < 0`, odd `j`, and `α < 0`, `radialFunc` has no positive real zeros for `c > 0`. -/
theorem radialPosZeroSet_eq_empty_of_neg_of_odd_of_alpha_neg (m : ℕ) {k : ℤ} (hk : k < 0)
    {j : ℕ} (hj : Odd j) {α : ℝ} (hα : α < 0) :
    ∀ c > 0, (∀ r > 0, radialFunc m k j c α r ≠ 0) ∧ radialPosZeroSet m k j c α = ∅ ∧
      (radialPosZeroSet m k j c α).Finite ∧ (radialPosZeroSet m k j c α).ncard = 0 := fun c hc ↦
  empty_and_ncard fun r hr ↦ by
    have hn : -((-k).toNat : ℤ) = k := by omega
    have := pow_pos hr m
    have := mul_neg_of_neg_of_pos (by nlinarith : 2 * c * α < 0)
      (inv_pos.mpr (pow_pos hr (-k).toNat))
    rw [radialFunc_apply, hj.neg_one_pow, ← hn, zpow_neg, zpow_natCast]; linarith

/-- For `0 < m`, `k < 0`, even `j`, and `α < 0`, `radialFunc` has a unique positive real zero. -/
theorem existsUnique_pos_zero_of_neg_of_even_of_alpha_neg {m : ℕ} (hm : 0 < m)
    {k : ℤ} (hk : k < 0) {j : ℕ} (hj : Even j) {α : ℝ} (hα : α < 0) :
    ∀ c > 0, (∃! r : ℝ, 0 < r ∧ radialFunc m k j c α r = 0) ∧
      (radialPosZeroSet m k j c α).Finite ∧ (radialPosZeroSet m k j c α).ncard = 1 := by
  intro c hc; let n : ℕ := (-k).toNat
  have hn_pos : 0 < n := by omega
  have hn_cast : -(n : ℤ) = k := by omega
  have hca : 2 * c * α < 0 := mul_neg_of_pos_of_neg (by positivity) hα
  have hmono := strictMonoOn_pow_sub_inv hm hn_pos (show 0 < -(2 * c * α) by linarith)
  have hrad : ∀ r, radialFunc m k j c α r = r ^ m - -(2 * c * α) * (r ^ n)⁻¹ - 1 := fun _ ↦ by
    simp only [radialFunc_apply, hj.neg_one_pow, ← hn_cast, zpow_neg, zpow_natCast]; ring
  let P : ℝ → ℝ := fun r ↦ r ^ (m + n) - r ^ n + 2 * c * α; let R : ℝ := 2 - 2 * c * α
  have hR : 1 < R := by dsimp [R]; linarith
  have hPR : 0 < P R := by
    have h1 := pow_le_pow_right₀ hR.le (by omega : n + 1 ≤ m + n)
    have h2 : 1 ≤ R ^ n := one_le_pow₀ hR.le; rw [pow_succ] at h1; dsimp [P, R] at h1 ⊢; nlinarith
  exact radial_existsUnique_of_ivt P (R := R) (by linarith) (by dsimp [P]; fun_prop)
    (Or.inl ⟨by dsimp [P]; rw [zero_pow (by omega), zero_pow hn_pos.ne']; linarith, hPR⟩)
    (fun r hr ↦ by
      have hrn : r ^ n ≠ 0 := pow_ne_zero n hr.ne'; rw [hrad]; dsimp [P]; rw [pow_add]
      exact ⟨fun h ↦ by field_simp [hrn] at h; linarith, fun h ↦ by field_simp [hrn]; linarith⟩)
    (fun hr₁ hr₂ h1 h2 ↦ hmono.injOn hr₁ hr₂ <| by rw [hrad] at h1 h2; linarith)

/-- For `0 < m`, `k < 0`, odd `j`, and `α > 0`, `radialFunc` has a unique positive real zero. -/
theorem existsUnique_pos_zero_of_neg_of_odd_of_alpha_pos {m : ℕ} (hm : 0 < m)
    {k : ℤ} (hk : k < 0) {j : ℕ} (hj : Odd j) {α : ℝ} (hα : 0 < α) :
    ∀ c > 0, (∃! r : ℝ, 0 < r ∧ radialFunc m k j c α r = 0) ∧
      (radialPosZeroSet m k j c α).Finite ∧ (radialPosZeroSet m k j c α).ncard = 1 := by
  intro c hc; let n : ℕ := (-k).toNat
  have hn_pos : 0 < n := by omega
  have hn_cast : -(n : ℤ) = k := by omega
  have hca : 0 < 2 * c * α := by positivity
  have hmono := strictMonoOn_pow_sub_inv hm hn_pos hca
  have hrad : ∀ r, radialFunc m k j c α r = -(r ^ m - 2 * c * α * (r ^ n)⁻¹) - 1 := fun _ ↦ by
    simp only [radialFunc_apply, hj.neg_one_pow, ← hn_cast, zpow_neg, zpow_natCast]; ring
  let Q : ℝ → ℝ := fun r ↦ -r ^ (m + n) - r ^ n + 2 * c * α; let R : ℝ := 1 + 2 * c * α
  have hQR : Q R < 0 := by
    have h1 : R ≤ R ^ n := by simpa using pow_le_pow_right₀ (by dsimp [R]; linarith) hn_pos
    have := pow_pos (by dsimp [R]; linarith : 0 < R) (m + n); dsimp [Q, R] at h1 ⊢; linarith
  exact radial_existsUnique_of_ivt Q (R := R) (by dsimp [R]; linarith) (by dsimp [Q]; fun_prop)
    (Or.inr ⟨hQR, by dsimp [Q]; rw [zero_pow (by omega), zero_pow hn_pos.ne']; linarith⟩)
    (fun r hr ↦ by
      have hrn : r ^ n ≠ 0 := pow_ne_zero n hr.ne'; rw [hrad]; dsimp [Q]; rw [pow_add]
      exact ⟨fun h ↦ by field_simp [hrn] at h; linarith, fun h ↦ by field_simp [hrn]; linarith⟩)
    (fun hr₁ hr₂ h1 h2 ↦ hmono.injOn hr₁ hr₂ <| by rw [hrad] at h1 h2; linarith)

private lemma negCritParam_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (α : ℝ) :
    negCritParam m n α = ((((n : ℝ) / ((m + n : ℕ) : ℝ)) ^ (1 / (m : ℝ))) ^ n *
      ((m : ℝ) / ((m + n : ℕ) : ℝ))) / (2 * α) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hmn : (0 : ℝ) < (m + n : ℕ) := by positivity
  let r₀ : ℝ := ((n : ℝ) / ((m + n : ℕ) : ℝ)) ^ (1 / (m : ℝ))
  rw [negCritParam_def]; congr 1
  change r₀ ^ n - r₀ ^ (m + n) = r₀ ^ n * ((m : ℝ) / ((m + n : ℕ) : ℝ))
  rw [pow_add, mul_comm (r₀ ^ m), rpow_one_div_nat_pow (div_pos hn' hmn).le hm]
  field_simp [hmn.ne']; rw [Nat.cast_add]; ring

/-- When `0 < m`, `0 < n`, and `0 < α`, `negCritParam m n α` is strictly positive. -/
lemma negCritParam_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {α : ℝ} (hα : 0 < α) :
    0 < negCritParam m n α := by
  have : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmn : (0 : ℝ) < (m + n : ℕ) := by positivity
  have := Real.rpow_pos_of_pos (div_pos hn' hmn) (1 / (m : ℝ))
  rw [negCritParam_eq hm hn α]; positivity

/-- Rational-power identity for `(negCritParam m n α) ^ m`, eliminating fractional exponents. -/
lemma negCritParam_pow {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {α : ℝ} (hα : 0 < α) :
    (negCritParam m n α) ^ m =
      ((m : ℝ) ^ m * (n : ℝ) ^ n) / ((2 * α) ^ m * ((m + n : ℕ) : ℝ) ^ (m + n)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hmn : (0 : ℝ) < (m + n : ℕ) := by positivity
  let r₀ : ℝ := ((n : ℝ) / ((m + n : ℕ) : ℝ)) ^ (1 / (m : ℝ))
  rw [negCritParam_eq hm hn α]; change (r₀ ^ n * ((m : ℝ) / ((m + n : ℕ) : ℝ)) / (2 * α)) ^ m = _
  rw [div_pow, mul_pow, show (r₀ ^ n) ^ m = (n : ℝ) ^ n / ((m + n : ℕ) : ℝ) ^ n by
      rw [← pow_mul, mul_comm n m, pow_mul, rpow_one_div_nat_pow (div_pos hn' hmn).le hm, div_pow],
    div_pow, pow_add ((m + n : ℕ) : ℝ) m n]
  field_simp [pow_ne_zero m (by positivity : 2 * α ≠ 0), pow_ne_zero m hmn.ne',
    pow_ne_zero n hmn.ne']

/-- Characterization of `c < negCritParam m n α` for `c > 0` by integer-exponent inequalities. -/
lemma lt_negCritParam_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {α c : ℝ}
    (hα : 0 < α) (hc : 0 < c) : c < negCritParam m n α ↔
      (2 * c * α) ^ m * ((m + n : ℕ) : ℝ) ^ (m + n) < (m : ℝ) ^ m * (n : ℝ) ^ n := by
  rw [← pow_lt_pow_iff_left₀ hc.le (negCritParam_pos hm hn hα).le hm.ne',
    negCritParam_pow hm hn hα, lt_div_iff₀ (by positivity), two_mul_pow_comm]; ring_nf

/-- Characterization of `negCritParam m n α < c` for `c > 0` by integer-exponent inequalities. -/
lemma negCritParam_lt_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {α c : ℝ}
    (hα : 0 < α) (hc : 0 < c) : negCritParam m n α < c ↔
      (m : ℝ) ^ m * (n : ℝ) ^ n < (2 * c * α) ^ m * ((m + n : ℕ) : ℝ) ^ (m + n) := by
  rw [← pow_lt_pow_iff_left₀ (negCritParam_pos hm hn hα).le hc.le hm.ne',
    negCritParam_pow hm hn hα, div_lt_iff₀ (by positivity), two_mul_pow_comm]; ring_nf

/-- Positive-real zero classification of `radialFunc` for `0 < m`, `0 < n`, even `j`, `α > 0`. -/
theorem pos_zeros_of_neg_natCast_of_even_of_alpha_pos {m n j : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hj : Even j) {α : ℝ} (hα : 0 < α) :
    (∀ c ∈ Set.Ioo 0 (negCritParam m n α), (∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧
        ∀ r > 0, radialFunc m (-(n : ℤ)) j c α r = 0 ↔ r = r₁ ∨ r = r₂) ∧
      (radialPosZeroSet m (-(n : ℤ)) j c α).Finite ∧
      (radialPosZeroSet m (-(n : ℤ)) j c α).ncard = 2) ∧
    ((∃! r : ℝ, 0 < r ∧ radialFunc m (-(n : ℤ)) j (negCritParam m n α) α r = 0) ∧
      (radialPosZeroSet m (-(n : ℤ)) j (negCritParam m n α) α).Finite ∧
      (radialPosZeroSet m (-(n : ℤ)) j (negCritParam m n α) α).ncard = 1) ∧
    (∀ c > negCritParam m n α, (∀ r > 0, radialFunc m (-(n : ℤ)) j c α r ≠ 0) ∧
      radialPosZeroSet m (-(n : ℤ)) j c α = ∅ ∧ (radialPosZeroSet m (-(n : ℤ)) j c α).Finite ∧
      (radialPosZeroSet m (-(n : ℤ)) j c α).ncard = 0) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hmn : (0 : ℝ) < (m + n : ℕ) := by positivity
  let g : ℝ → ℝ := fun r ↦ r ^ n - r ^ (m + n)
  let r₀ : ℝ := ((n : ℝ) / ((m + n : ℕ) : ℝ)) ^ (1 / (m : ℝ))
  have hr₀ : 0 < r₀ := Real.rpow_pos_of_pos (div_pos hn' hmn) _
  have hr₀m : r₀ ^ m = (n : ℝ) / ((m + n : ℕ) : ℝ) :=
    rpow_one_div_nat_pow (div_pos hn' hmn).le hm
  have hr₀_lt : r₀ < 1 := by
    have : (n : ℝ) / ((m + n : ℕ) : ℝ) < 1 := by rw [div_lt_one hmn]; exact_mod_cast (by omega)
    by_contra hge; linarith [one_le_pow₀ (not_lt.mp hge) (n := m)]
  have hderiv : ∀ r, deriv g r = r ^ (n - 1) * ((n : ℝ) - ((m + n : ℕ) : ℝ) * r ^ m) := fun r ↦ by
    have hdg : HasDerivAt g ((n : ℝ) * r ^ (n - 1) - ((m + n : ℕ) : ℝ) * r ^ (m + n - 1)) r :=
      (hasDerivAt_pow n r).sub (hasDerivAt_pow (m + n) r)
    rw [hdg.deriv, show r ^ (m + n - 1) = r ^ (n - 1) * r ^ m by rw [← pow_add]; congr 1; omega]
    ring
  have hg : Continuous g := by dsimp [g]; fun_prop
  refine unimodal_arch_summary hα hr₀ hr₀_lt
    (by rw [show negCritParam m n α = g r₀ / (2 * α) from negCritParam_def m n α]
        field_simp [hα.ne'])
    (fun c {r} hr ↦ by
      have hrn : r ^ n ≠ 0 := pow_ne_zero n hr.ne'
      rw [radialFunc_apply, hj.neg_one_pow, zpow_neg, zpow_natCast]; dsimp [g]; rw [pow_add]
      exact ⟨fun e ↦ by field_simp [hrn] at e; linarith, fun e ↦ by field_simp [hrn]; linarith⟩)
    hg (by simp [g, zero_pow hn.ne', zero_pow (by omega : m + n ≠ 0)]) (by simp [g])
    (strictMonoOn_of_deriv_pos (convex_Icc 0 r₀) hg.continuousOn fun r hr ↦ by
      rw [interior_Icc] at hr
      have hrm := pow_lt_pow_left₀ hr.2 hr.1.le hm.ne'; rw [hr₀m, lt_div_iff₀ hmn] at hrm
      rw [hderiv r]; exact mul_pos (pow_pos hr.1 (n - 1)) (by linarith))
    (strictAntiOn_of_deriv_neg (convex_Ici r₀) hg.continuousOn fun r hr ↦ by
      rw [interior_Ici] at hr
      have hrm := pow_lt_pow_left₀ hr hr₀.le hm.ne'; rw [hr₀m, div_lt_iff₀ hmn] at hrm
      rw [hderiv r]; exact mul_neg_of_pos_of_neg (pow_pos (hr₀.trans hr) (n - 1)) (by linarith))

/-- Existential threshold statement for `0 < m`, `k < 0`, even `j`, and `α > 0`. -/
theorem exists_crit_neg_of_even_of_alpha_pos {m : ℕ} (hm : 0 < m) {k : ℤ} (hk : k < 0)
    {j : ℕ} (hj : Even j) {α : ℝ} (hα : 0 < α) :
    ∃ c₀ > 0, (∀ c ∈ Set.Ioo 0 c₀, (∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧
          ∀ r > 0, radialFunc m k j c α r = 0 ↔ r = r₁ ∨ r = r₂) ∧
        (radialPosZeroSet m k j c α).Finite ∧ (radialPosZeroSet m k j c α).ncard = 2) ∧
      ((∃! r : ℝ, 0 < r ∧ radialFunc m k j c₀ α r = 0) ∧
        (radialPosZeroSet m k j c₀ α).Finite ∧ (radialPosZeroSet m k j c₀ α).ncard = 1) ∧
      (∀ c > c₀, (∀ r > 0, radialFunc m k j c α r ≠ 0) ∧ radialPosZeroSet m k j c α = ∅ ∧
        (radialPosZeroSet m k j c α).Finite ∧ (radialPosZeroSet m k j c α).ncard = 0) := by
  let n : ℕ := (-k).toNat
  have hn_pos : 0 < n := by omega
  have hn : -(n : ℤ) = k := by omega
  refine ⟨negCritParam m n α, negCritParam_pos hm hn_pos hα, ?_⟩
  rw [← hn]; exact pos_zeros_of_neg_natCast_of_even_of_alpha_pos hm hn_pos hj hα

/-! ### Unified per-ray finiteness, `Set.ncard`, and monotonicity summaries -/

/-- For `0 < m`, `k ≠ 0`, `|k| < m`, and `0 < c`, `radialPosZeroSet m k j c α` is finite. -/
theorem finite_radialPosZeroSet {m : ℕ} {k : ℤ} (hm : 0 < m) (hk : k ≠ 0) (hkm : |k| < m)
    (j : ℕ) {c : ℝ} (hc : 0 < c) (α : ℝ) : (radialPosZeroSet m k j c α).Finite := by
  rcases Nat.even_or_odd j with hj | hj <;> rcases lt_trichotomy α 0 with hα | hα | hα
  · rcases lt_or_gt_of_ne hk with h | h
    exacts [(existsUnique_pos_zero_of_neg_of_even_of_alpha_neg hm h hj hα c hc).2.1,
      (existsUnique_pos_zero_of_pos_of_even_of_alpha_neg h
        ((le_abs_self k).trans_lt hkm) hj hα c hc).2.1]
  · exact (existsUnique_pos_zero_of_even_of_alpha_eq_zero hm k hj hα c hc).2.1
  · rcases lt_or_gt_of_ne hk with h | h
    · obtain ⟨c₀, _, h1, h2, h3⟩ := exists_crit_neg_of_even_of_alpha_pos hm h hj hα
      rcases lt_trichotomy c c₀ with hlt | rfl | hgt
      exacts [(h1 c ⟨hc, hlt⟩).2.1, h2.2.1, (h3 c hgt).2.2.1]
    · exact (existsUnique_pos_zero_of_pos_of_even_of_alpha_pos hm h hj hα c hc).2.1
  · rcases lt_or_gt_of_ne hk with h | h
    exacts [(radialPosZeroSet_eq_empty_of_neg_of_odd_of_alpha_neg m h hj hα c hc).2.2.1,
      (radialPosZeroSet_eq_empty_of_pos_of_odd_of_alpha_neg m h hj hα c hc).2.2.1]
  · exact (radialPosZeroSet_eq_empty_of_odd_of_alpha_eq_zero m k hj hα c hc).2.2.1
  · rcases lt_or_gt_of_ne hk with h | h
    · exact (existsUnique_pos_zero_of_neg_of_odd_of_alpha_pos hm h hj hα c hc).2.1
    · obtain ⟨c₀, _, h1, h2, h3⟩ :=
        exists_crit_pos_of_odd_of_alpha_pos h ((le_abs_self k).trans_lt hkm) hj hα
      rcases lt_trichotomy c c₀ with hlt | rfl | hgt
      exacts [(h1 c ⟨hc, hlt⟩).2.2.1, h2.2.1, (h3 c hgt).2.1]

/-- For `0 < k < m`, even `j`, and `0 < c`, `(radialPosZeroSet m (k : ℤ) j c α).ncard = 1`. -/
lemma ncard_radialPosZeroSet_natCast_of_even {m k j : ℕ} (hk : 0 < k) (hkm : k < m)
    (hj : Even j) {c : ℝ} (hc : 0 < c) (α : ℝ) : (radialPosZeroSet m (k : ℤ) j c α).ncard = 1 := by
  rcases lt_trichotomy α 0 with hα | hα | hα
  exacts [(existsUnique_pos_zero_of_pos_of_even_of_alpha_neg (Nat.cast_pos.mpr hk)
      (Nat.cast_lt.mpr hkm) hj hα c hc).2.2,
    (existsUnique_pos_zero_of_even_of_alpha_eq_zero (hk.trans hkm) (k : ℤ) hj hα c hc).2.2,
    (existsUnique_pos_zero_of_pos_of_even_of_alpha_pos (hk.trans hkm)
      (Nat.cast_pos.mpr hk) hj hα c hc).2.2]

/-- For `0 < k`, odd `j`, `0 < c`, and `α ≤ 0`, `(radialPosZeroSet m (k : ℤ) j c α).ncard = 0`. -/
lemma ncard_radialPosZeroSet_natCast_of_odd_of_nonpos {m k j : ℕ} (hk : 0 < k) (hj : Odd j)
    {c α : ℝ} (hc : 0 < c) (hα : α ≤ 0) : (radialPosZeroSet m (k : ℤ) j c α).ncard = 0 := by
  rcases lt_or_eq_of_le hα with h | h
  exacts [(radialPosZeroSet_eq_empty_of_pos_of_odd_of_alpha_neg m
      (Nat.cast_pos.mpr hk) hj h c hc).2.2.2,
    (radialPosZeroSet_eq_empty_of_odd_of_alpha_eq_zero m (k : ℤ) hj h c hc).2.2.2]

/-- For `0 < k < m`, odd `j`, `α > 0`, and `0 < c < posCritParam`, `ncard = 0`. -/
lemma ncard_radialPosZeroSet_natCast_eq_zero_of_lt {m k j : ℕ} (hk : 0 < k) (hkm : k < m)
    (hj : Odd j) {α c : ℝ} (hα : 0 < α) (hc₀ : 0 < c) (hc : c < posCritParam m k α) :
    (radialPosZeroSet m (k : ℤ) j c α).ncard = 0 :=
  ((pos_zeros_of_natCast_of_odd_of_alpha_pos hk hkm hj hα).1 c ⟨hc₀, hc⟩).2.2.2

/-- At `c = posCritParam m k α` (`0 < k < m`, odd `j`, `α > 0`), `ncard = 1`. -/
lemma ncard_radialPosZeroSet_natCast_crit {m k j : ℕ} (hk : 0 < k) (hkm : k < m) (hj : Odd j)
    {α : ℝ} (hα : 0 < α) : (radialPosZeroSet m (k : ℤ) j (posCritParam m k α) α).ncard = 1 :=
  (pos_zeros_of_natCast_of_odd_of_alpha_pos hk hkm hj hα).2.1.2.2

/-- For `0 < k < m`, odd `j`, `α > 0`, and `posCritParam < c`, `ncard = 2`. -/
lemma ncard_radialPosZeroSet_natCast_eq_two_of_gt {m k j : ℕ} (hk : 0 < k) (hkm : k < m)
    (hj : Odd j) {α c : ℝ} (hα : 0 < α) (hc : posCritParam m k α < c) :
    (radialPosZeroSet m (k : ℤ) j c α).ncard = 2 :=
  ((pos_zeros_of_natCast_of_odd_of_alpha_pos hk hkm hj hα).2.2 c hc).2.2

/-- For `0 < k < m`, odd `j`, `α > 0`, `c ↦ (radialPosZeroSet m k j c α).ncard` is monotone. -/
lemma monotoneOn_ncard_radialPosZeroSet_natCast_of_odd_of_pos {m k j : ℕ}
    (hk : 0 < k) (hkm : k < m) (hj : Odd j) {α : ℝ} (hα : 0 < α) :
    MonotoneOn (fun c ↦ (radialPosZeroSet m (k : ℤ) j c α).ncard) (Set.Ioi 0) := by
  intro c₁ hc₁ _ _ hle; dsimp only
  rcases lt_trichotomy c₁ (posCritParam m k α) with h1 | rfl | h1
  · rw [ncard_radialPosZeroSet_natCast_eq_zero_of_lt hk hkm hj hα hc₁ h1]; exact Nat.zero_le _
  · rcases eq_or_lt_of_le hle with rfl | hlt
    exacts [le_rfl, by rw [ncard_radialPosZeroSet_natCast_crit hk hkm hj hα,
      ncard_radialPosZeroSet_natCast_eq_two_of_gt hk hkm hj hα hlt]; omega]
  · rw [ncard_radialPosZeroSet_natCast_eq_two_of_gt hk hkm hj hα h1,
      ncard_radialPosZeroSet_natCast_eq_two_of_gt hk hkm hj hα (h1.trans_le hle)]

/-- For `0 < k < m`, `c ↦ (radialPosZeroSet m (k : ℤ) j c α).ncard` is monotone on `(0, ∞)`. -/
lemma monotoneOn_ncard_radialPosZeroSet_natCast {m k : ℕ} (hk : 0 < k) (hkm : k < m) (j : ℕ)
    (α : ℝ) : MonotoneOn (fun c ↦ (radialPosZeroSet m (k : ℤ) j c α).ncard) (Set.Ioi 0) := by
  rcases Nat.even_or_odd j with hj | hj
  · exact const_mono fun _ hc ↦ ncard_radialPosZeroSet_natCast_of_even hk hkm hj hc α
  · rcases le_or_gt α 0 with hα | hα
    exacts [const_mono fun _ hc ↦ ncard_radialPosZeroSet_natCast_of_odd_of_nonpos hk hj hc hα,
      monotoneOn_ncard_radialPosZeroSet_natCast_of_odd_of_pos hk hkm hj hα]

/-- For `0 < m`, `k < 0`, even `j`, `0 < c`, `α ≤ 0`, `(radialPosZeroSet m k j c α).ncard = 1`. -/
lemma ncard_radialPosZeroSet_neg_of_even_of_nonpos {m j : ℕ} {k : ℤ} (hm : 0 < m) (hk : k < 0)
    (hj : Even j) {c α : ℝ} (hc : 0 < c) (hα : α ≤ 0) : (radialPosZeroSet m k j c α).ncard = 1 := by
  rcases lt_or_eq_of_le hα with h | h
  exacts [(existsUnique_pos_zero_of_neg_of_even_of_alpha_neg hm hk hj h c hc).2.2,
    (existsUnique_pos_zero_of_even_of_alpha_eq_zero hm k hj h c hc).2.2]

/-- For `k < 0`, odd `j`, `0 < c`, and `α ≤ 0`, `(radialPosZeroSet m k j c α).ncard = 0`. -/
lemma ncard_radialPosZeroSet_neg_of_odd_of_nonpos {m j : ℕ} {k : ℤ} (hk : k < 0) (hj : Odd j)
    {c α : ℝ} (hc : 0 < c) (hα : α ≤ 0) : (radialPosZeroSet m k j c α).ncard = 0 := by
  rcases lt_or_eq_of_le hα with h | h
  exacts [(radialPosZeroSet_eq_empty_of_neg_of_odd_of_alpha_neg m hk hj h c hc).2.2.2,
    (radialPosZeroSet_eq_empty_of_odd_of_alpha_eq_zero m k hj h c hc).2.2.2]

/-- For `0 < m`, `k < 0`, odd `j`, `0 < c`, `α > 0`, `(radialPosZeroSet m k j c α).ncard = 1`. -/
lemma ncard_radialPosZeroSet_neg_of_odd_of_pos {m j : ℕ} {k : ℤ} (hm : 0 < m) (hk : k < 0)
    (hj : Odd j) {c α : ℝ} (hc : 0 < c) (hα : 0 < α) : (radialPosZeroSet m k j c α).ncard = 1 :=
  (existsUnique_pos_zero_of_neg_of_odd_of_alpha_pos hm hk hj hα c hc).2.2

/-- For `0 < m`, `k < 0`, even `j`, `α > 0`, and `0 < c < negCritParam`, `ncard = 2`. -/
lemma ncard_radialPosZeroSet_neg_eq_two_of_lt {m j : ℕ} {k : ℤ} (hm : 0 < m) (hk : k < 0)
    (hj : Even j) {α c : ℝ} (hα : 0 < α) (hc₀ : 0 < c) (hc : c < negCritParam m (-k).toNat α) :
    (radialPosZeroSet m k j c α).ncard = 2 := by
  rw [show k = -((-k).toNat : ℤ) by omega]
  exact ((pos_zeros_of_neg_natCast_of_even_of_alpha_pos hm (by omega) hj hα).1 c ⟨hc₀, hc⟩).2.2

/-- At `c = negCritParam m (-k).toNat α` (`0 < m`, `k < 0`, even `j`, `α > 0`), `ncard = 1`. -/
lemma ncard_radialPosZeroSet_neg_crit {m j : ℕ} {k : ℤ} (hm : 0 < m) (hk : k < 0) (hj : Even j)
    {α : ℝ} (hα : 0 < α) : (radialPosZeroSet m k j (negCritParam m (-k).toNat α) α).ncard = 1 := by
  let n : ℕ := (-k).toNat; change (radialPosZeroSet m k j (negCritParam m n α) α).ncard = 1
  rw [show k = -(n : ℤ) by omega]
  exact (pos_zeros_of_neg_natCast_of_even_of_alpha_pos hm (by omega : 0 < n) hj hα).2.1.2.2

/-- For `0 < m`, `k < 0`, even `j`, `α > 0`, and `negCritParam < c`, `ncard = 0`. -/
lemma ncard_radialPosZeroSet_neg_eq_zero_of_gt {m j : ℕ} {k : ℤ} (hm : 0 < m) (hk : k < 0)
    (hj : Even j) {α c : ℝ} (hα : 0 < α) (hc : negCritParam m (-k).toNat α < c) :
    (radialPosZeroSet m k j c α).ncard = 0 := by
  rw [show k = -((-k).toNat : ℤ) by omega]
  exact ((pos_zeros_of_neg_natCast_of_even_of_alpha_pos hm (by omega) hj hα).2.2 c hc).2.2.2

/-- For `0 < m`, `k < 0`, even `j`, `α > 0`, `(radialPosZeroSet m k j · α).ncard` is antitone. -/
lemma antitoneOn_ncard_radialPosZeroSet_neg_of_even_of_pos {m j : ℕ} {k : ℤ}
    (hm : 0 < m) (hk : k < 0) (hj : Even j) {α : ℝ} (hα : 0 < α) :
    AntitoneOn (fun c ↦ (radialPosZeroSet m k j c α).ncard) (Set.Ioi 0) := by
  intro c₁ hc₁ c₂ hc₂ hle; dsimp only
  rcases lt_trichotomy c₂ (negCritParam m (-k).toNat α) with h2 | h2 | h2
  · rw [ncard_radialPosZeroSet_neg_eq_two_of_lt hm hk hj hα hc₁ (hle.trans_lt h2),
      ncard_radialPosZeroSet_neg_eq_two_of_lt hm hk hj hα hc₂ h2]
  · rw [h2] at hle ⊢
    rcases eq_or_lt_of_le hle with rfl | hlt
    exacts [le_rfl, by rw [ncard_radialPosZeroSet_neg_crit hm hk hj hα,
      ncard_radialPosZeroSet_neg_eq_two_of_lt hm hk hj hα hc₁ hlt]; omega]
  · rw [ncard_radialPosZeroSet_neg_eq_zero_of_gt hm hk hj hα h2]; exact Nat.zero_le _

/-- For `0 < m`, `k < 0`, `c ↦ (radialPosZeroSet m k j c α).ncard` is antitone on `(0, ∞)`. -/
lemma antitoneOn_ncard_radialPosZeroSet_neg {m : ℕ} {k : ℤ} (hm : 0 < m) (hk : k < 0)
    (j : ℕ) (α : ℝ) : AntitoneOn (fun c ↦ (radialPosZeroSet m k j c α).ncard) (Set.Ioi 0) := by
  rcases Nat.even_or_odd j with hj | hj <;> rcases le_or_gt α 0 with hα | hα
  exacts [const_anti fun _ hc ↦ ncard_radialPosZeroSet_neg_of_even_of_nonpos hm hk hj hc hα,
    antitoneOn_ncard_radialPosZeroSet_neg_of_even_of_pos hm hk hj hα,
    const_anti fun _ hc ↦ ncard_radialPosZeroSet_neg_of_odd_of_nonpos hk hj hc hα,
    const_anti fun _ hc ↦ ncard_radialPosZeroSet_neg_of_odd_of_pos hm hk hj hc hα]

end Papers.arxiv_2506_14966

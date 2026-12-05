module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter M Johnson, "An analysis of Euclid's
   geometrical foundations", arXiv:2501.17406, https://arxiv.org/abs/2501.17406. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17406.RigidityAndAngles
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Repeated Angle Bisection and Dedekind-Cut Angle Magnitude

This module formalizes the second part of Section 7 (`Rigidity and angle measure`,
`arXiv:2501.17406`, `Eucl.tex` lines 560--571) under standard Lean axioms: existence and
uniqueness of angle bisectors (`exists_angleBisector`, `angleHalf`), repeated bisection of a right
angle into dyadic rational angles `(m / 2^{n+1}) · 180°` for `0 < m < 2^{n+1}` (`unitDyadic`,
`dyadicAngle`), Dedekind-cut numerical angle magnitude `angleMagnitude : AngleClass → ℝ` in
`[0°, 180°]` with `angleMagnitude_rightAngle = 90`, additivity and subtractivity of angle
magnitudes realizing Euclid's first four Common Notions (`angleMagnitude_add`,
`angleMagnitude_sub`, `angleMagnitude_of_angleCong`), and infinitesimal angles
(`IsInfinitesimalAngle`, `angleMagnitude_eq_zero_iff_infinitesimal`,
`angleMagnitude_supplement_of_infinitesimal`, `angleMagnitude_pos_and_lt_180_of_not_infinitesimal`,
`angleMagnitude_eq_iff_infinitesimal_diff`).

## Main declarations

- `exists_angleBisector`, `angleHalf`, `angleHalf_spec`, `angleHalf_unique`.
- `unitDyadic`, `dyadicAngle`, `dyadicAngle_two_pow`, `dyadicAngle_supplement`,
  `dyadicAngle_scale`, `dyadicAngle_add`, `dyadicAngle_lt_iff`.
- `angleLowerCut`, `angleMagnitude`, `angleMagnitude_mem_Icc`, `angleMagnitude_mono`,
  `angleMagnitude_dyadicAngle`, `angleMagnitude_rightAngle`, `angleMagnitude_supplement`,
  `angleMagnitude_add`, `angleMagnitude_sub`, `angleMagnitude_of_angleCong`.
- `IsInfinitesimalAngle`, `angleMagnitude_eq_zero_iff_infinitesimal`,
  `angleMagnitude_supplement_of_infinitesimal`,
  `angleMagnitude_pos_and_lt_180_of_not_infinitesimal`,
  `angleMagnitude_eq_iff_infinitesimal_diff`.

## Source correspondence

- `Eucl.tex` (`arXiv:2501.17406`, Section 7, lines 560--571):
  - Repeated bisection and dyadic rational angles `(m / 2^n) · 90°`: `exists_angleBisector`,
    `angleHalf`, `unitDyadic`, `dyadicAngle`.
  - Dedekind-cut angle magnitude in `[0°, 180°]` and Common Notions 1--4: `angleLowerCut`,
    `angleMagnitude`, `angleMagnitude_rightAngle`, `angleMagnitude_add`, `angleMagnitude_sub`,
    `angleMagnitude_of_angleCong`.
  - Infinitesimal angles, their supplements of magnitude `180°`, strict `(0, 180)` bounds for
    non-infinitesimal angles, and determination of angles up to adding/subtracting an
    infinitesimal angle: `IsInfinitesimalAngle`, `angleMagnitude_eq_zero_iff_infinitesimal`,
    `angleMagnitude_supplement_of_infinitesimal`,
    `angleMagnitude_pos_and_lt_180_of_not_infinitesimal`,
    `angleMagnitude_eq_iff_infinitesimal_diff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_17406

open BirkhoffGeometry

section AngleBisectionAndMagnitude

variable {P : Type*} {L : Set (Set P)} {B : P → P → P → Prop} {cong : P → P → P → P → Prop}
  (hF : EuclidFoundation L B cong) (hDrop : HasDropPerpendicular L B cong)

local notation "angInt" => angleInterior L B
local notation "angCong" => AngleCong L B cong
local notation "propAng" => IsProperAngle L
local notation "lTh" => lineThrough L
local notation "lLeft" => mem_lineThrough_left L
local notation "lRight" => mem_lineThrough_right L
local notation "lComm" => lineThrough_comm L
local notation "lMem" => lineThrough_mem
local notation "exRay" => SegmentCongruenceAxioms.existsUnique_ray
local notation "AC" => AngleClass hF hDrop
local notation "mkA" => AngleClass.mk' hF hDrop
local notation "sndA" => AngleClass.sound hF hDrop
local notation "ALt" => AngleLt hF hDrop
local notation "ALe" => AngleLe hF hDrop
local notation "ASum" => IsAngleSum hF hDrop
local notation "RAng" => rightAngleClass hF hDrop
local notation "supp" => supplement hF hDrop
local notation "ltTrans" => AngleLt.trans hF hDrop
local notation "ltIrrefl" => AngleLt.irrefl hF hDrop
local notation "ltTri" => AngleLt.trichotomy hF hDrop
local notation "sComm" => IsAngleSum.comm hF hDrop
local notation "sUniq" => IsAngleSum.unique hF hDrop
local notation "sAssoc" => IsAngleSum.assoc hF hDrop
local notation "sumLt" => isAngleSum_lt_of_lt hF hDrop
local notation "propInt" => properAngle_of_mem_angleInterior

private lemma n12' (hL : IsIncidenceGeometry L) {a b c : P}
    (h : ¬ AreCollinear L a b c) : a ≠ b := ne₁₂_of_not_areCollinear hL h

private lemma n23' (hL : IsIncidenceGeometry L) {a b c : P}
    (h : ¬ AreCollinear L a b c) : b ≠ c := ne₂₃_of_not_areCollinear hL h

private lemma n13' (hL : IsIncidenceGeometry L) {a b c : P}
    (h : ¬ AreCollinear L a b c) : a ≠ c := ne₁₃_of_not_areCollinear hL h

private lemma colMem' (hL : IsIncidenceGeometry L) {a b : P} (hab : a ≠ b) (c : P) :
    AreCollinear L a b c ↔ c ∈ lineThrough L a b :=
  areCollinear_iff_mem_lineThrough hL hab c

private lemma raySub (hB : BetweennessAxioms L B) (hL : IsIncidenceGeometry L) (o a : P)
    (hoa : o ≠ a) : ray B o a ⊆ lineThrough L o a := hB.ray_subset_lineThrough hL o a hoa

private lemma rayEq (hB : BetweennessAxioms L B) (hL : IsIncidenceGeometry L) {o a b : P}
    (hoa : o ≠ a) (hb : b ∈ ray B o a \ {o}) : ray B o b = ray B o a := hB.ray_eq_of_mem hL hoa hb

private lemma target_mem_openRay (B : P → P → P → Prop) {o a : P} (hoa : o ≠ a) :
    a ∈ ray B o a \ {o} := ⟨target_mem_ray B o a, hoa.symm⟩

private lemma eq_lineThrough_of_mem_left (hL : IsIncidenceGeometry L) {o a b : P}
    (hoa : o ≠ a) (hob : o ≠ b) (hb : b ∈ lTh o a) : lTh o b = lTh o a :=
  (eq_lineThrough_of_mem hL hob (lMem hL hoa) (lLeft o a) hb).symm

private lemma properAngle_swap {a b c : P} (hnc : propAng a b c) : propAng c b a :=
  fun h ↦ hnc h.perm₁₃

private lemma not_areCollinear_of_mem_openRays (hL : IsIncidenceGeometry L)
    (hB : BetweennessAxioms L B) {a b c a₁ c₁ : P} (hnc : ¬ AreCollinear L a b c)
    (ha₁ : a₁ ∈ ray B b a \ {b}) (hc₁ : c₁ ∈ ray B b c \ {b}) : ¬ AreCollinear L a₁ b c₁ := by
  have hba := (n12' hL hnc).symm; have hbc := n23' hL hnc
  have hline_a := eq_lineThrough_of_mem_left hL hba (Ne.symm ha₁.2) (raySub hB hL b a hba ha₁.1)
  have hline_c := eq_lineThrough_of_mem_left hL hbc (Ne.symm hc₁.2) (raySub hB hL b c hbc hc₁.1)
  intro hcol; have hc₁_ba : c₁ ∈ lTh b a := hline_a ▸ (colMem' hL (Ne.symm ha₁.2) c₁).mp hcol.perm₁₂
  exact hnc ((colMem' hL hba c).mpr ((hline_c.symm.trans
    (eq_lineThrough_of_mem_left hL hba (Ne.symm hc₁.2) hc₁_ba)) ▸ lRight b c)).perm₁₂

local notation "tRay" => target_mem_openRay B
local notation "notColRay" => not_areCollinear_of_mem_openRays

/-- Every proper angle has an angle bisector (`Eucl.tex` Section 7). -/
theorem exists_angleBisector (A : AC) : ∃ H : AC, ASum H H A := by
  let hL := hF.incidence; let hB := hF.betweenness; let hPS := hF.planeSep; let hC := hF.congruence
  refine Quotient.inductionOn A fun α ↦ ?_
  have hoa := (n12' hL α.proper).symm; have hoc := n23' hL α.proper
  obtain ⟨c₁, ⟨hc₁_r, hoc₁⟩, _⟩ := exRay hC hoc hoa
  have hnc₁ := notColRay hL hB α.proper (tRay hoa) hc₁_r
  obtain ⟨m, ha₁mc₁, hm_cong⟩ := hF.midpoints (n13' hL hnc₁)
  have hm_int : m ∈ angInt α.left α.vertex α.right :=
    angleInterior_congr_rays hL hB hPS α.proper (tRay hoa) hc₁_r ▸
      mem_angleInterior_of_between hL hB hnc₁ ha₁mc₁
  have hp := propInt hL α.proper hm_int; have hmc₁_p :=
    properAngle_swap (propInt hL hnc₁ (mem_angleInterior_of_between hL hB hnc₁ ha₁mc₁)).2
  have hcong_bis : angCong α.left α.vertex m m α.vertex α.right :=
    ((AngleCong.of_sss hF hp.1 hmc₁_p hoc₁ (hC.refl α.vertex m)
      (hC.trans (hC.symm (hC.cong_comm hm_cong)) (hC.swap_left m α.left))).trans hF hDrop
      (AngleCong.swap_sides hF hmc₁_p)).of_ray_eq hp.1 hp.2 rfl rfl rfl
      (rayEq hB hL hoc hc₁_r).symm
  exact ⟨mkA hp.1, α.left, α.vertex, α.right, m, α.proper, hm_int, rfl, (sndA hcong_bis).symm, rfl⟩

/-- The unique half `A / 2` of an angle congruence class `A`. -/
noncomputable def angleHalf (A : AC) : AC := Classical.choose (exists_angleBisector hF hDrop A)

/-- The half-angle `angleHalf A` satisfies `IsAngleSum (angleHalf A) (angleHalf A) A`. -/
lemma angleHalf_spec (A : AC) : ASum (angleHalf hF hDrop A) (angleHalf hF hDrop A) A :=
  Classical.choose_spec (exists_angleBisector hF hDrop A)

/-- Uniqueness of the angle bisector `A / 2`. -/
lemma angleHalf_unique {H A : AC} (h : ASum H H A) : angleHalf hF hDrop A = H := by
  rcases ltTri (angleHalf hF hDrop A) H with hlt | heq | hgt
  exacts [absurd (sumLt (angleHalf_spec hF hDrop A) h (Or.inr hlt) (Or.inr hlt) (Or.inl hlt))
    (ltIrrefl A), heq,
    absurd (sumLt h (angleHalf_spec hF hDrop A) (Or.inr hgt) (Or.inr hgt) (Or.inl hgt))
      (ltIrrefl A)]

/-- The `n`-fold repeated bisection `R / 2^n` of a right angle (`Eucl.tex` Section 7). -/
noncomputable def unitDyadic (n : ℕ) : AC :=
  Nat.rec (rightAngleClass hF hDrop) (fun _ ih ↦ angleHalf hF hDrop ih) n

local notation "uDyad" => unitDyadic hF hDrop

/-- Every proper bisection `R / 2^(n+1)` is strictly less than a right angle. -/
lemma unitDyadic_lt_rightAngle (n : ℕ) : ALt (uDyad (n + 1)) (rightAngleClass hF hDrop) := by
  induction n with
  | zero => exact (angleHalf_spec hF hDrop RAng).lt_left hF hDrop
  | succ n ih => exact ltTrans ((angleHalf_spec hF hDrop (uDyad (n + 1))).lt_left hF hDrop) ih

/-- Every proper bisection `R / 2^(n+1)` is strictly less than `supp A` when `A < R`. -/
lemma unitDyadic_lt_supplement_of_lt_rightAngle {A : AC} (hA : ALt A (rightAngleClass hF hDrop))
    (n : ℕ) : ALt (uDyad (n + 1)) (supp A) := ltTrans (unitDyadic_lt_rightAngle hF hDrop n)
  (by simpa [supplement_rightAngleClass] using (supplement_lt_iff hF hDrop).mpr hA)

private structure DyadicLevel (n : ℕ) where
  val : ∀ (m : ℕ), 0 < m → m ≤ 2 ^ n → AC
  one : val 1 Nat.zero_lt_one Nat.one_le_two_pow = unitDyadic hF hDrop n
  top : val (2 ^ n) (Nat.two_pow_pos n) le_rfl = RAng
  lt_top : ∀ {m : ℕ} (hm0 : 0 < m) (hm : m < 2 ^ n), ALt (val m hm0 (Nat.le_of_lt hm)) RAng
  add : ∀ {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ 2 ^ n),
    ASum (val a ha (by omega)) (val b hb (by omega)) (val (a + b) (by omega) hab)

private noncomputable def dyadicLevelStep (n : ℕ) (Ln : DyadicLevel hF hDrop n) :
    DyadicLevel hF hDrop (n + 1) :=
  let u := uDyad (n + 1); have hp : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
  let v : ∀ (m : ℕ), 0 < m → m ≤ 2 ^ (n + 1) → AC := fun m hm0 hm ↦
    if he : m % 2 = 0 then Ln.val (m / 2) (by omega) (by omega) else if hm1 : m = 1 then u
    else angleAdd hF hDrop (Ln.val (m / 2) (by omega) (by omega)) u
      (unitDyadic_lt_supplement_of_lt_rightAngle hF hDrop (Ln.lt_top (by omega) (by omega)) n)
  have hv_even : ∀ {m : ℕ} (hm0 : 0 < m) (hm : m ≤ 2 ^ (n + 1)) (he : m % 2 = 0),
      v m hm0 hm = Ln.val (m / 2) (by omega) (by omega) :=
        fun _ _ he ↦ dite_eq_left_of_eq_true (eq_true he)
  have hv_odd : ∀ {m : ℕ} (hm1 : 1 < m) (hm : m ≤ 2 ^ (n + 1)) (ho : m % 2 ≠ 0),
      ASum (Ln.val (m / 2) (by omega) (by omega)) u (v m (by omega) hm) := fun {m} _ hm ho ↦ by
    dsimp only [v]; rw [dite_eq_right_of_eq_false (eq_false ho),
      dite_eq_right_of_eq_false (eq_false (by omega))]; exact angleAdd_spec hF hDrop _ _ _
  have hu_sum : ASum u u (Ln.val 1 Nat.zero_lt_one Nat.one_le_two_pow) :=
    Ln.one ▸ angleHalf_spec hF hDrop (uDyad n)
  have h_even_odd : ∀ {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ 2 ^ (n + 1)),
      x % 2 = 0 → y % 2 ≠ 0 →
      ASum (v x hx (by omega)) (v y hy (by omega)) (v (x + y) (by omega) hxy) := by
    intro x y hx hy hxy hxe hyo; rw [hv_even hx (by omega) hxe]; by_cases hy1 : y = 1
    · subst hy1; change ASum _ u _
      simpa only [show (x + 1) / 2 = x / 2 by omega] using hv_odd (by omega) hxy (by omega)
    · obtain ⟨S, hS1, hS2⟩ := sAssoc (Ln.add (by omega : 0 < x / 2) (by omega : 0 < y / 2)
        (by omega)) (by simpa only [show (x + y) / 2 = x / 2 + y / 2 by omega] using
          (hv_odd (m := x + y) (by omega) hxy (by omega)))
      rwa [sUniq hS1 (hv_odd (by omega) (by omega) hyo)] at hS2
  have h_one_odd : ∀ {y : ℕ} (hy1 : 1 < y) (hy : 1 + y ≤ 2 ^ (n + 1)) (hyo : y % 2 ≠ 0),
      ASum (v 1 Nat.zero_lt_one (by omega)) (v y (by omega) (by omega)) (v (1 + y) (by omega) hy) :=
    fun {y} hy1 hy hyo ↦ by
      rw [hv_even (by omega) hy (by omega : (1 + y) % 2 = 0)]
      simp only [show (1 + y) / 2 = y / 2 + 1 by omega]; obtain ⟨S, hS1, hS2⟩ := sAssoc hu_sum
        (sComm (Ln.add (a := y / 2) (b := 1) (by omega) Nat.zero_lt_one (by omega)))
      rwa [sUniq (sComm hS1) (hv_odd (by omega) (by omega) hyo)] at hS2
  { val := v, one := rfl
    top := by rw [hv_even (Nat.two_pow_pos (n + 1)) le_rfl (by omega)]
              simp only [show 2 ^ (n + 1) / 2 = 2 ^ n by omega]; exact Ln.top
    lt_top := by
      intro m hm0 hm; by_cases he : m % 2 = 0
      · rw [hv_even hm0 (Nat.le_of_lt hm) he]; exact Ln.lt_top (by omega) (by omega)
      · by_cases hm1 : m = 1
        · subst hm1; exact unitDyadic_lt_rightAngle hF hDrop n
        · have hk1_le : m / 2 + 1 ≤ 2 ^ n := by omega
          have hlt_k1 := sumLt (hv_odd (by omega) (Nat.le_of_lt hm) he)
            (Ln.add (by omega) Nat.zero_lt_one hk1_le) (Or.inl rfl)
            (Or.inr (hu_sum.lt_left hF hDrop)) (Or.inr (hu_sum.lt_left hF hDrop))
          rcases Nat.eq_or_lt_of_le hk1_le with heq | hlt
          · simp only [heq] at hlt_k1; rwa [Ln.top] at hlt_k1
          · exact ltTrans hlt_k1 (Ln.lt_top (by omega) hlt)
    add := by
      intro a b ha hb hab; by_cases hae : a % 2 = 0 <;> by_cases hbe : b % 2 = 0
      · rw [hv_even ha (by omega) hae, hv_even hb (by omega) hbe,
          hv_even (by omega) hab (by omega : (a + b) % 2 = 0)]
        simp only [show (a + b) / 2 = a / 2 + b / 2 by omega]
        exact Ln.add (by omega) (by omega) (by omega)
      · exact h_even_odd ha hb hab hae hbe
      · simpa only [show b + a = a + b by omega] using sComm (h_even_odd hb ha (by omega) hbe hae)
      · rw [hv_even (by omega) hab (by omega : (a + b) % 2 = 0)]
        by_cases ha1 : a = 1 <;> by_cases hb1 : b = 1
        · subst ha1 hb1; exact hu_sum
        · subst ha1; simpa [hv_even (by omega) hab (by omega)] using h_one_odd (by omega) hab hbe
        · subst hb1; simpa [hv_even (by omega) hab (by omega), show 1 + a = a + 1 by omega] using
            sComm (h_one_odd (by omega) (by omega) hae)
        · simp only [show (a + b) / 2 = a / 2 + b / 2 + 1 by omega]; obtain ⟨S₁, hB1, hS₁⟩ := sAssoc
            (Ln.add (by omega : 0 < a / 2) (by omega : 0 < b / 2) (by omega))
            (Ln.add (by omega) Nat.zero_lt_one (by omega : a / 2 + b / 2 + 1 ≤ 2 ^ n))
          obtain ⟨S₂, hu1, hS₂⟩ := sAssoc (sComm hu_sum) (sComm hB1)
          rw [sUniq (sComm hu1) (hv_odd (by omega) (by omega) hbe)] at hS₂
          obtain ⟨S₃, hA1, hS₃⟩ := sAssoc (sComm hS₂) (sComm hS₁)
          rw [sUniq hA1 (sComm (hv_odd (by omega) (by omega) hae))] at hS₃; exact sComm hS₃ }

private noncomputable def dyadicLevel : (n : ℕ) → DyadicLevel hF hDrop n
  | 0 => ⟨fun _ _ _ ↦ RAng, rfl, rfl, fun _ hm ↦ by simp at hm; omega,
      fun _ _ hab ↦ by simp at hab; omega⟩
  | n + 1 => dyadicLevelStep hF hDrop n (dyadicLevel n)

/-- The dyadic rational angle `(m / 2^{n+1}) · 180°` for `0 < m < 2^{n+1}` (`Eucl.tex` §7). -/
noncomputable def dyadicAngle (m n : ℕ) (hm0 : 0 < m) (hm : m < 2 ^ (n + 1)) : AC :=
  if h1 : m < 2 ^ n then (dyadicLevel hF hDrop n).val m hm0 (Nat.le_of_lt h1)
  else if m = 2 ^ n then RAng
  else supp ((dyadicLevel hF hDrop n).val (2 ^ (n + 1) - m) (by omega)
    (by rw [Nat.pow_succ] at hm; omega))

local notation "dLev" => dyadicLevel hF hDrop
local notation "dyad" => dyadicAngle hF hDrop

private lemma dyadicAngle_lt_two_pow {m n : ℕ} (hm0 : 0 < m) (hm : m < 2 ^ n) :
    dyad m n hm0 (by rw [Nat.pow_succ]; omega) =
      (dLev n).val m hm0 (Nat.le_of_lt hm) := by
  dsimp only [dyadicAngle]; exact dite_eq_left_of_eq_true (eq_true hm)

local notation "dLt2" => dyadicAngle_lt_two_pow hF hDrop

/-- The half-turn midpoint dyadic angle `(2^n / 2^{n+1}) · 180°` equals `rightAngleClass`. -/
lemma dyadicAngle_two_pow (n : ℕ) : dyadicAngle hF hDrop (2 ^ n) n (Nat.two_pow_pos n)
    (by rw [Nat.pow_succ]; have := Nat.two_pow_pos n; omega) = rightAngleClass hF hDrop := by
  dsimp only [dyadicAngle]; rw [dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl _)),
    ite_eq_left_of_eq_true _ _ (eq_true rfl)]

private lemma dyadicAngle_gt_two_pow {m n : ℕ} (hm1 : 2 ^ n < m) (hm : m < 2 ^ (n + 1)) :
    dyad m n (by omega) hm = supp ((dLev n).val (2 ^ (n + 1) - m)
      (by omega) (by rw [Nat.pow_succ] at hm; omega)) := by
  dsimp only [dyadicAngle]; rw [dite_eq_right_of_eq_false (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

local notation "dGt2" => dyadicAngle_gt_two_pow hF hDrop

/-- The supplement of dyadic angle `m / 2^{n+1}` is `(2^{n+1} - m) / 2^{n+1}`. -/
lemma dyadicAngle_supplement {m n : ℕ} (hm0 : 0 < m) (hm : m < 2 ^ (n + 1)) :
    supp (dyad m n hm0 hm) = dyad (2 ^ (n + 1) - m) n (by omega) (by omega) := by
  have hp : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n; by_cases h1 : m < 2 ^ n
  · rw [dLt2 hm0 h1, dGt2 (by omega) (by omega)]
    simp only [show 2 ^ (n + 1) - (2 ^ (n + 1) - m) = m by omega]
  · by_cases h2 : m = 2 ^ n
    · subst h2; rw [dyadicAngle_two_pow, supplement_rightAngleClass]
      simpa only [show 2 ^ (n + 1) - 2 ^ n = 2 ^ n by omega] using
        (dyadicAngle_two_pow hF hDrop n).symm
    · rw [dGt2 (by omega) hm, supplement_supplement, dLt2 (by omega) (by omega)]

/-- Doubling numerator and denominator leaves a dyadic angle unchanged. -/
lemma dyadicAngle_scale {m n : ℕ} (hm0 : 0 < m) (hm : m < 2 ^ (n + 1)) :
    dyad (2 * m) (n + 1) (by omega) (by rw [Nat.pow_succ]; omega) = dyad m n hm0 hm := by
  have hp1 : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
  have hp2 : 2 ^ (n + 2) = 2 ^ (n + 1) * 2 := Nat.pow_succ 2 (n + 1)
  have hval_double : ∀ {k : ℕ} (hk0 : 0 < k) (hk : k ≤ 2 ^ n),
      (dLev (n + 1)).val (2 * k) (by omega) (by rw [hp1]; omega) = (dLev n).val k hk0 hk :=
    fun {k} _ _ ↦ by
      dsimp only [dyadicLevel, dyadicLevelStep]
      rw [dite_eq_left_of_eq_true (eq_true (by omega : (2 * k) % 2 = 0))]; congr 1; omega
  by_cases h1 : m < 2 ^ n
  · rw [dLt2 (by omega) (by rw [hp1]; omega), dLt2 hm0 h1]; exact hval_double hm0 (Nat.le_of_lt h1)
  · by_cases h2 : m = 2 ^ n
    · subst h2; rw [dyadicAngle_two_pow]
      simpa only [show 2 * 2 ^ n = 2 ^ (n + 1) by rw [hp1]; omega] using
        dyadicAngle_two_pow hF hDrop (n + 1)
    · rw [dGt2 (by rw [hp1]; omega) (by rw [hp2]; omega), dGt2 (by omega) hm]
      simp only [show 2 ^ (n + 2) - 2 * m = 2 * (2 ^ (n + 1) - m) by omega]
      exact congrArg supp (hval_double (by omega) (by omega))

/-- Additivity of dyadic angles at the same dyadic resolution `2^{n+1}`. -/
lemma dyadicAngle_add {a b n : ℕ} (ha0 : 0 < a) (hb0 : 0 < b) (hab : a + b < 2 ^ (n + 1)) :
    ASum (dyad a n ha0 (by omega)) (dyad b n hb0 (by omega)) (dyad (a + b) n (by omega) hab) := by
  have hp : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n; let Ln := dLev n
  have h_le_top : ∀ {x y : ℕ} (hx0 : 0 < x) (hy0 : 0 < y) (hxy : x + y ≤ 2 ^ n),
      ASum (dyad x n hx0 (by omega)) (dyad y n hy0 (by omega)) (dyad (x + y) n (by omega) (by
        omega)) := by
    intro x y hx0 hy0 hxy; rw [dLt2 hx0 (by omega), dLt2 hy0 (by omega)]
    rcases Nat.eq_or_lt_of_le hxy with heq | hlt
    · have htop : dyad (x + y) n (by omega) (by omega) = RAng := by
        simp only [heq]; exact dyadicAngle_two_pow hF hDrop n
      have h1 := Ln.add hx0 hy0 hxy
      have hv_eq : Ln.val (x + y) (by omega) hxy = Ln.val (2 ^ n) (Nat.two_pow_pos n) le_rfl :=
        by congr 1
      rwa [htop, ← Ln.top, ← hv_eq]
    · rw [dLt2 (by omega) hlt]; exact Ln.add hx0 hy0 hxy
  have h_right_plus : ∀ {x : ℕ} (hx0 : 0 < x) (hx : x < 2 ^ n),
      ASum RAng (dyad x n hx0 (by omega)) (dyad (2 ^ n + x) n (by omega) (by omega)) := by
    intro x hx0 hx; have hsum := h_le_top (by omega : 0 < 2 ^ n - x) hx0 (by omega)
    simp only [show 2 ^ n - x + x = 2 ^ n by omega, dyadicAngle_two_pow] at hsum
    have hs := isAngleSum_supplement_of_isAngleSum hF hDrop hsum
    rw [supplement_rightAngleClass, dyadicAngle_supplement] at hs
    simpa only [show 2 ^ (n + 1) - (2 ^ n - x) = 2 ^ n + x by omega] using hs
  have h_lt_gt : ∀ {x y : ℕ} (hx0 : 0 < x) (hy0 : 0 < y) (hxy : x + y < 2 ^ (n + 1)),
      x < 2 ^ n → 2 ^ n < y → ASum (dyad x n hx0 (by omega)) (dyad y n hy0 (by omega))
        (dyad (x + y) n (by omega) hxy) := by
    intro x y hx0 hy0 hxy hx1 hy1
    have hsum := h_le_top (by omega : 0 < 2 ^ (n + 1) - (x + y)) hx0 (by omega)
    simp only [show 2 ^ (n + 1) - (x + y) + x = 2 ^ (n + 1) - y by omega] at hsum
    have hs := isAngleSum_supplement_of_isAngleSum hF hDrop hsum
    rw [dyadicAngle_supplement, dyadicAngle_supplement] at hs
    simp only [show 2 ^ (n + 1) - (2 ^ (n + 1) - y) = y by omega,
      show 2 ^ (n + 1) - (2 ^ (n + 1) - (x + y)) = x + y by omega] at hs; exact sComm hs
  by_cases hab_le : a + b ≤ 2 ^ n
  · exact h_le_top ha0 hb0 hab_le
  · by_cases ha2 : a = 2 ^ n
    · subst ha2; rw [dyadicAngle_two_pow]; exact h_right_plus hb0 (by omega)
    · by_cases hb2 : b = 2 ^ n
      · subst hb2; rw [dyadicAngle_two_pow]
        simpa only [show 2 ^ n + a = a + 2 ^ n by omega] using sComm (h_right_plus ha0 (by omega))
      · by_cases ha1 : a < 2 ^ n
        · by_cases hb1 : b < 2 ^ n
          · have hsum1 := h_le_top ha0 (by omega : 0 < 2 ^ n - a) (by omega)
            simp only [show a + (2 ^ n - a) = 2 ^ n by omega, dyadicAngle_two_pow] at hsum1
            have hsum2 :=
              h_le_top (by omega : 0 < 2 ^ n - a) (by omega : 0 < a + b - 2 ^ n) (by omega)
            simp only [show 2 ^ n - a + (a + b - 2 ^ n) = b by omega] at hsum2
            have hr := h_right_plus (by omega : 0 < a + b - 2 ^ n)
              (by omega : a + b - 2 ^ n < 2 ^ n)
            simp only [show 2 ^ n + (a + b - 2 ^ n) = a + b by omega] at hr
            obtain ⟨S, hS1, hS2⟩ := sAssoc hsum1 hr; rwa [sUniq hS1 hsum2] at hS2
          · exact h_lt_gt ha0 hb0 hab ha1 (by omega)
        · simpa only [show b + a = a + b by omega] using
            sComm (h_lt_gt hb0 ha0 (by omega) (by omega) (by omega))

local notation "dAdd" => dyadicAngle_add hF hDrop

/-- Strict order of dyadic angles at the same resolution reduces to `<` on numerators. -/
lemma dyadicAngle_lt_iff {a b n : ℕ}
    (ha0 : 0 < a) (ha : a < 2 ^ (n + 1)) (hb0 : 0 < b) (hb : b < 2 ^ (n + 1)) :
    ALt (dyad a n ha0 ha) (dyad b n hb0 hb) ↔ a < b := by
  have hlt_of : ∀ {x y : ℕ} (hx0 : 0 < x) (hx : x < 2 ^ (n + 1)) (hy0 : 0 < y)
      (hy : y < 2 ^ (n + 1)), x < y → ALt (dyad x n hx0 hx) (dyad y n hy0 hy) :=
    fun {x y} hx0 _ _ hy hxy ↦ by simpa only [show x + (y - x) = y by omega] using
      (dAdd hx0 (by omega : 0 < y - x) (by omega)).lt_left hF hDrop
  refine ⟨fun hlt ↦ ?_, hlt_of ha0 ha hb0 hb⟩; rcases Nat.lt_trichotomy a b with h | rfl | h
  exacts [h, absurd hlt (ltIrrefl _), absurd (ltTrans hlt (hlt_of hb0 hb ha0 ha h)) (ltIrrefl _)]

local notation "dLtIff" => dyadicAngle_lt_iff hF hDrop

/-- Lower Dedekind cut of dyadic rational angles `(m / 2^{n+1}) · 180° < A` (`Eucl.tex` §7). -/
@[expose] def angleLowerCut (A : AC) : Set ℝ :=
  insert 0 {q : ℝ | ∃ (m n : ℕ) (hm0 : 0 < m) (hm : m < 2 ^ (n + 1)),
    q = (m : ℝ) / (2 : ℝ) ^ (n + 1) * 180 ∧ ALt (dyad m n hm0 hm) A}

/-- Definitional expansion of `angleLowerCut`. -/
lemma angleLowerCut_def (A : AC) :
    angleLowerCut hF hDrop A =
      insert 0 {q : ℝ | ∃ (m n : ℕ) (hm0 : 0 < m) (hm : m < 2 ^ (n + 1)),
        q = (m : ℝ) / (2 : ℝ) ^ (n + 1) * 180 ∧ ALt (dyad m n hm0 hm) A} := rfl

/-- Membership characterization for `angleLowerCut`. -/
@[simp, grind =] lemma mem_angleLowerCut_iff {A : AC} {q : ℝ} :
    q ∈ angleLowerCut hF hDrop A ↔ q = 0 ∨
      ∃ (m n : ℕ) (hm0 : 0 < m) (hm : m < 2 ^ (n + 1)),
        q = (m : ℝ) / (2 : ℝ) ^ (n + 1) * 180 ∧ ALt (dyad m n hm0 hm) A := Iff.rfl

/-- Dedekind-cut angle magnitude `μ(A) ∈ [0, 180]` in degrees (`Eucl.tex` Section 7). -/
noncomputable def angleMagnitude (A : AC) : ℝ := sSup (angleLowerCut hF hDrop A)

local notation "mag" => angleMagnitude hF hDrop

private lemma le_180_of_mem_angleLowerCut (A : AC) {q : ℝ} (hq : q ∈ angleLowerCut hF hDrop A) :
    q ≤ 180 := by
  rcases hq with rfl | ⟨m, n, _, hm, rfl, _⟩
  · norm_num
  · have hlt : (m : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast Nat.le_of_lt hm
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith

private lemma angleLowerCut_bddAbove (A : AC) : BddAbove (angleLowerCut hF hDrop A) :=
  ⟨180, fun _ hq ↦ le_180_of_mem_angleLowerCut hF hDrop A hq⟩

private lemma angleMagnitude_le_of_mem_cut {A : AC} {m n : ℕ} (hm0 : 0 < m) (hm : m < 2 ^ (n + 1))
    (hlt : ALt (dyad m n hm0 hm) A) : (m : ℝ) / (2 : ℝ) ^ (n + 1) * 180 ≤ mag A :=
  le_csSup (angleLowerCut_bddAbove hF hDrop A) (Or.inr ⟨m, n, hm0, hm, rfl, hlt⟩)

local notation "magCutLe" => angleMagnitude_le_of_mem_cut hF hDrop

private lemma exists_two_pow_div_lt (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, c / (2 : ℝ) ^ (k + 1) < ε := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (c / ε) one_lt_two
  have h1 : c / ε < (2 : ℝ) ^ (k + 1) :=
    lt_of_lt_of_le hk (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [div_lt_iff₀ hε] at h1; exact ⟨k, (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

/-- Every proper angle has numerical magnitude in `[0, 180]`. -/
theorem angleMagnitude_mem_Icc (A : AC) : mag A ∈ Set.Icc (0 : ℝ) 180 :=
  ⟨le_csSup (angleLowerCut_bddAbove hF hDrop A) (Set.mem_insert 0 _),
   csSup_le ⟨0, Set.mem_insert 0 _⟩ fun _ hq ↦ le_180_of_mem_angleLowerCut hF hDrop A hq⟩

/-- `angleMagnitude` is monotone with respect to `AngleLe`. -/
theorem angleMagnitude_mono {A C : AC} (hle : ALe A C) : mag A ≤ mag C :=
  hle.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ csSup_le ⟨0, Set.mem_insert 0 _⟩ fun _ hq ↦
    hq.elim (fun h ↦ h ▸ (angleMagnitude_mem_Icc hF hDrop C).1)
      fun ⟨_, _, hm0, hm, hq_eq, hltA⟩ ↦ hq_eq ▸ magCutLe hm0 hm (ltTrans hltA hlt)

local notation "magMono" => angleMagnitude_mono hF hDrop
local notation "magIcc" => angleMagnitude_mem_Icc hF hDrop

private lemma dyadic_rat_eq (m n N : ℕ) (hn : n ≤ N) :
    (m : ℝ) / (2 : ℝ) ^ (n + 1) * 180 = ((2 ^ (N - n) * m : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1) * 180 := by
  have hpow : (2 : ℝ) ^ (N + 1) = (2 : ℝ) ^ (N - n) * (2 : ℝ) ^ (n + 1) := by
    rw [← pow_add]; congr 1; omega
  push_cast; rw [hpow]; field_simp

private lemma sSup_cut_add_le {X Y : AC} {B : ℝ} (h0 : 0 ≤ B) (hXB : mag X ≤ B) (hYB : mag Y ≤ B)
    (hall : ∀ {m₁ n₁ m₂ n₂ : ℕ} (hm₁0 : 0 < m₁) (hm₁ : m₁ < 2 ^ (n₁ + 1))
      (hm₂0 : 0 < m₂) (hm₂ : m₂ < 2 ^ (n₂ + 1)), ALt (dyad m₁ n₁ hm₁0 hm₁) X →
      ALt (dyad m₂ n₂ hm₂0 hm₂) Y →
      (m₁ : ℝ) / (2 : ℝ) ^ (n₁ + 1) * 180 + (m₂ : ℝ) / (2 : ℝ) ^ (n₂ + 1) * 180 ≤ B) :
    mag X + mag Y ≤ B := by
  have h2 : ∀ x ∈ angleLowerCut hF hDrop X, mag Y ≤ B - x := fun x hx ↦
    csSup_le ⟨0, Set.mem_insert 0 _⟩ fun y hy ↦ by
      rcases hx with rfl | ⟨m₁, n₁, hm₁0, hm₁, rfl, hlt₁⟩ <;>
        rcases hy with rfl | ⟨m₂, n₂, hm₂0, hm₂, rfl, hlt₂⟩
      exacts [by linarith, by linarith [magCutLe hm₂0 hm₂ hlt₂],
        by linarith [magCutLe hm₁0 hm₁ hlt₁], by linarith [hall hm₁0 hm₁ hm₂0 hm₂ hlt₁ hlt₂]]
  have h1 : mag X ≤ B - mag Y := csSup_le ⟨0, Set.mem_insert 0 _⟩ fun x hx ↦ by linarith [h2 x hx]
  linarith

private lemma dyadicAngle_lift {m n N : ℕ} (hn : n ≤ N) (hm0 : 0 < m) (hm : m < 2 ^ (n + 1)) :
    ∃ (hm'0 : 0 < 2 ^ (N - n) * m) (hm' : 2 ^ (N - n) * m < 2 ^ (N + 1)),
      dyad (2 ^ (N - n) * m) N hm'0 hm' = dyad m n hm0 hm := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hlt_d : ∀ k : ℕ, 2 ^ (n + k - n) * m < 2 ^ (n + k + 1) := fun k ↦ by
    rw [show n + k - n = k by omega, show n + k + 1 = (n + 1) + k by omega, Nat.pow_add,
      Nat.mul_comm (2 ^ (n + 1))]; exact Nat.mul_lt_mul_of_pos_left hm (Nat.two_pow_pos k)
  refine ⟨by positivity, hlt_d d, ?_⟩; induction d with
  | zero => simp
  | succ d ih =>
    have hlt_s : 2 * (2 ^ (n + d - n) * m) < 2 ^ ((n + d) + 1 + 1) := by
      have hd := hlt_d d; rw [Nat.pow_succ]; omega
    have hcong : dyad (2 ^ (n + (d + 1) - n) * m) (n + (d + 1)) (by positivity) (hlt_d (d + 1)) =
        dyad (2 * (2 ^ (n + d - n) * m)) ((n + d) + 1) (by positivity) hlt_s := by
      congr 1; rw [show n + (d + 1) - n = d + 1 by omega, show n + d - n = d by omega]; ring
    exact hcong.trans ((dyadicAngle_scale hF hDrop (by positivity) (hlt_d d)).trans (ih (by omega)))

local notation "dLift" => dyadicAngle_lift hF hDrop

private lemma dyadicAngle_lift_pair {m₁ n₁ m₂ n₂ : ℕ} (hm₁0 : 0 < m₁) (hm₁ : m₁ < 2 ^ (n₁ + 1))
    (hm₂0 : 0 < m₂) (hm₂ : m₂ < 2 ^ (n₂ + 1)) :
    ∃ (N a b : ℕ) (ha0 : 0 < a) (ha : a < 2 ^ (N + 1)) (hb0 : 0 < b) (hb : b < 2 ^ (N + 1)),
      dyad a N ha0 ha = dyad m₁ n₁ hm₁0 hm₁ ∧ dyad b N hb0 hb = dyad m₂ n₂ hm₂0 hm₂ ∧
      (m₁ : ℝ) / (2 : ℝ) ^ (n₁ + 1) * 180 + (m₂ : ℝ) / (2 : ℝ) ^ (n₂ + 1) * 180 =
        ((a + b : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1) * 180 := by
  obtain ⟨N, hN⟩ : ∃ N, N = max n₁ n₂ := ⟨_, rfl⟩
  obtain ⟨ha0, ha, hsc1⟩ := dLift (hN ▸ le_max_left n₁ n₂) hm₁0 hm₁
  obtain ⟨hb0, hb, hsc2⟩ := dLift (hN ▸ le_max_right n₁ n₂) hm₂0 hm₂
  refine ⟨N, _, _, ha0, ha, hb0, hb, hsc1, hsc2, ?_⟩
  rw [dyadic_rat_eq m₁ n₁ N (hN ▸ le_max_left n₁ n₂),
    dyadic_rat_eq m₂ n₂ N (hN ▸ le_max_right n₁ n₂), Nat.cast_add, add_div, add_mul]

private lemma angleLe_of_not_lt {X Y : AC} (hnot : ¬ ALt Y X) : ALe X Y := by
  rcases ltTri X Y with h | heq | h; exacts [Or.inr h, Or.inl heq, absurd h hnot]

/-- A dyadic rational angle `(m / 2^{n+1}) · 180°` has magnitude `(m / 2^{n+1}) * 180`. -/
theorem angleMagnitude_dyadicAngle {m n : ℕ} (hm0 : 0 < m) (hm : m < 2 ^ (n + 1)) :
    mag (dyad m n hm0 hm) = (m : ℝ) / (2 : ℝ) ^ (n + 1) * 180 := by
  apply le_antisymm
  · refine csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_; rintro q (rfl | ⟨m', n', hm'0, hm', rfl, hlt⟩)
    · positivity
    · let N := max n n'; obtain ⟨_, _, hsc1⟩ := dLift (le_max_right n n') hm'0 hm'
      obtain ⟨_, _, hsc2⟩ := dLift (le_max_left n n') hm0 hm; rw [← hsc1, ← hsc2, dLtIff] at hlt
      rw [dyadic_rat_eq m' n' N (le_max_right n n'), dyadic_rat_eq m n N (le_max_left n n')]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (N + 1) := by positivity
      have hleR : ((2 ^ (N - n') * m' : ℕ) : ℝ) ≤ (2 ^ (N - n) * m : ℕ) := Nat.cast_le.mpr hlt.le
      gcongr
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_; obtain ⟨k, hk⟩ := exists_two_pow_div_lt 180 hε
    have hlt_eps : 180 / (2 : ℝ) ^ (n + k + 2) < ε := lt_of_le_of_lt (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k + 1 ≤ n + k + 2)]) hk
    obtain ⟨h_up0, h_up, hsc⟩ := dyadicAngle_lift hF hDrop (N := n + k + 1) (by omega) hm0 hm
    have h_up_gt1 : 1 < 2 ^ (n + k + 1 - n) * m := by
      have := Nat.one_lt_two_pow (n := n + k + 1 - n) (by omega); nlinarith
    have hmem := magCutLe (by omega) (by omega) (show ALt (dyad (2 ^ (n + k + 1 - n) * m - 1)
      (n + k + 1) (by omega) (by omega)) (dyad m n hm0 hm) by
        rw [← hsc, dLtIff]; exact Nat.sub_lt h_up0 Nat.zero_lt_one)
    rw [Nat.cast_sub h_up0, sub_div, sub_mul, ← dyadic_rat_eq m n (n + k + 1) (by omega),
      Nat.cast_one, show n + k + 1 + 1 = n + k + 2 by omega] at hmem
    have : (1 : ℝ) / (2 : ℝ) ^ (n + k + 2) * 180 = 180 / (2 : ℝ) ^ (n + k + 2) := by ring
    linarith

/-- A right angle has numerical magnitude `90°` (`Eucl.tex` Section 7). -/
@[simp] theorem angleMagnitude_rightAngle : mag (rightAngleClass hF hDrop) = 90 := by
  rw [← dyadicAngle_two_pow hF hDrop 0, angleMagnitude_dyadicAngle]; norm_num

private lemma exists_dyadic_bracket (A : AC) (k : ℕ) :
    ∃ (m : ℕ) (hm : m < 2 ^ (k + 1)), (m : ℝ) / (2 : ℝ) ^ (k + 1) * 180 ≤ mag A ∧
      (∀ hm0 : 0 < m, ALt (dyad m k hm0 hm) A) ∧
      (∀ hm1 : m + 1 < 2 ^ (k + 1), ALe A (dyad (m + 1) k (by omega) hm1)) := by
  classical
  have hkpos : 1 ≤ 2 ^ (k + 1) - 1 := by have := Nat.two_pow_pos (k + 1); omega
  let P : ℕ → Prop := fun m ↦ ∃ (hm0 : 0 < m) (hm : m < 2 ^ (k + 1)), ALt (dyad m k hm0 hm) A
  by_cases hex : ∃ m ≤ 2 ^ (k + 1) - 1, P m
  · obtain ⟨m₀, hm₀_le, hm₀_P⟩ := hex; let m := Nat.findGreatest P (2 ^ (k + 1) - 1)
    obtain ⟨hm0, hm, hltm⟩ := Nat.findGreatest_spec hm₀_le hm₀_P
    refine ⟨m, hm, magCutLe hm0 hm hltm, fun _ ↦ hltm, fun hm1 ↦ ?_⟩
    exact angleLe_of_not_lt hF hDrop fun h ↦ by
      have hle := Nat.le_findGreatest (P := P) (m := m + 1) (n := 2 ^ (k + 1) - 1)
        (by omega) ⟨by omega, hm1, h⟩; omega
  · exact ⟨0, Nat.two_pow_pos (k + 1), by simpa using (magIcc A).1, fun hm0 ↦ by omega,
      fun hm1 ↦ angleLe_of_not_lt hF hDrop fun h ↦ hex ⟨1, hkpos, Nat.zero_lt_one, hm1, h⟩⟩

/-- **Magnitude of a supplement** (`Eucl.tex` Section 7): `μ(180° - A) = 180 - μ(A)`. -/
theorem angleMagnitude_supplement (A : AC) : mag (supp A) = 180 - mag A := by
  suffices hsum : mag A + mag (supp A) = 180 by linarith
  apply le_antisymm
  · refine sSup_cut_add_le hF hDrop (by norm_num) (magIcc A).2 (magIcc (supp A)).2
      fun {m₁ n₁ m₂ n₂} hm₁0 hm₁ hm₂0 hm₂ hlt₁ hlt₂ ↦ ?_
    obtain ⟨N, a, b, ha0, ha, hb0, hb, hsc1, hsc2, hrat⟩ :=
      dyadicAngle_lift_pair hF hDrop hm₁0 hm₁ hm₂0 hm₂
    have hp : 2 ^ (N + 1) = 2 ^ N * 2 := Nat.pow_succ 2 N
    have hlt₂' : ALt A (dyad (2 ^ (N + 1) - b) N (by omega) (by omega)) := by
      rw [← dyadicAngle_supplement hF hDrop hb0 hb]
      have h := (supplement_lt_iff hF hDrop).mpr (hsc2 ▸ hlt₂); rwa [supplement_supplement] at h
    have hlt_m := (dLtIff ha0 ha (by omega : 0 < 2 ^ (N + 1) - b)
      (by omega : 2 ^ (N + 1) - b < 2 ^ (N + 1))).mp (ltTrans (hsc1 ▸ hlt₁) hlt₂')
    rw [hrat]; have hpos : (0 : ℝ) < (2 : ℝ) ^ (N + 1) := by positivity
    have hleR : ((a + b : ℕ) : ℝ) ≤ (2 : ℝ) ^ (N + 1) := by
      exact_mod_cast (show a + b ≤ 2 ^ (N + 1) by omega)
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]; nlinarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨k, hstep⟩ := exists_two_pow_div_lt 180 hε
    obtain ⟨m, hm, hmag1, _, hup⟩ := exists_dyadic_bracket hF hDrop A k
    by_cases hm1 : m + 1 < 2 ^ (k + 1)
    · have hsupp_ge : ALe (dyad (2 ^ (k + 1) - (m + 1)) k (by omega) (by omega)) (supp A) := by
        rw [← dyadicAngle_supplement hF hDrop (m := m + 1) (n := k) (Nat.succ_pos m) hm1]
        exact (hup hm1).elim (fun h ↦ Or.inl (congrArg supp h.symm))
          (fun h ↦ Or.inr ((supplement_lt_iff hF hDrop).mpr h))
      have hmag2 := magMono hsupp_ge
      rw [angleMagnitude_dyadicAngle, Nat.cast_sub (Nat.le_of_lt hm1)] at hmag2; push_cast at hmag2
      have : (m : ℝ) / (2 : ℝ) ^ (k + 1) * 180 + ((2 : ℝ) ^ (k + 1) - ((m : ℝ) + 1)) /
          (2 : ℝ) ^ (k + 1) * 180 = 180 - 180 / (2 : ℝ) ^ (k + 1) := by field_simp; ring
      linarith
    · have hmag2 := (magIcc (supp A)).1
      rw [show m = 2 ^ (k + 1) - 1 by omega, Nat.cast_sub Nat.one_le_two_pow] at hmag1
      push_cast at hmag1; have : ((2 : ℝ) ^ (k + 1) - 1) / (2 : ℝ) ^ (k + 1) * 180 =
          180 - 180 / (2 : ℝ) ^ (k + 1) := by field_simp
      linarith

/-- **Euclid Common Notion 2 (Additivity)** (`Eucl.tex` §7): `μ(D) = μ(A) + μ(C)`. -/
theorem angleMagnitude_add {A C D : AC} (h : ASum A C D) : mag D = mag A + mag C := by
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨k, hstep⟩ := exists_two_pow_div_lt 360 hε
    obtain ⟨m₁, hm₁, hmag1, _, hup1⟩ := exists_dyadic_bracket hF hDrop A k
    obtain ⟨m₂, hm₂, hmag2, _, hup2⟩ := exists_dyadic_bracket hF hDrop C k
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have hval : ((m₁ : ℝ) + (m₂ : ℝ) + 2) / (2 : ℝ) ^ (k + 1) * 180 =
        (m₁ : ℝ) / (2 : ℝ) ^ (k + 1) * 180 + (m₂ : ℝ) / (2 : ℝ) ^ (k + 1) * 180 +
        360 / (2 : ℝ) ^ (k + 1) := by field_simp; ring
    by_cases hsum_big : 2 ^ (k + 1) ≤ m₁ + m₂ + 2
    · have hleR : (2 : ℝ) ^ (k + 1) ≤ (m₁ : ℝ) + (m₂ : ℝ) + 2 := by exact_mod_cast hsum_big
      have : 180 ≤ ((m₁ : ℝ) + (m₂ : ℝ) + 2) / (2 : ℝ) ^ (k + 1) * 180 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos]; nlinarith
      linarith [(magIcc D).2]
    · have hle_sum : ALe D (dyad (m₁ + m₂ + 2) k (by omega) (by omega)) := by
        have hadd := dyadicAngle_add hF hDrop (a := m₁ + 1) (b := m₂ + 1) (n := k)
          (by omega) (by omega) (by omega)
        simp only [show m₁ + 1 + (m₂ + 1) = m₁ + m₂ + 2 by omega] at hadd
        rcases hup1 (by omega) with rfl | h1 <;> rcases hup2 (by omega) with rfl | h2
        exacts [Or.inl (sUniq h hadd), Or.inr (sumLt h hadd (Or.inl rfl) (Or.inr h2) (Or.inr h2)),
          Or.inr (sumLt h hadd (Or.inr h1) (Or.inl rfl) (Or.inl h1)),
          Or.inr (sumLt h hadd (Or.inr h1) (Or.inr h2) (Or.inl h1))]
      have hmag_D := magMono hle_sum; rw [angleMagnitude_dyadicAngle] at hmag_D; push_cast at hmag_D
      linarith
  · refine sSup_cut_add_le hF hDrop (magIcc D).1 (magMono (Or.inr (h.lt_left hF hDrop)))
      (magMono (Or.inr (h.lt_right hF hDrop))) fun {m₁ n₁ m₂ n₂} hm₁0 hm₁ hm₂0 hm₂ hlt₁ hlt₂ ↦ ?_
    obtain ⟨N, a, b, ha0, ha, hb0, hb, hsc1, hsc2, hrat⟩ :=
      dyadicAngle_lift_pair hF hDrop hm₁0 hm₁ hm₂0 hm₂
    have hltC_supp := (isAngleSum_supplement_of_isAngleSum hF hDrop h).lt_right hF hDrop
    have hlt_sum : a + b < 2 ^ (N + 1) := by
      by_contra hnot; have h1 : ALt (supp A) (dyad (2 ^ (N + 1) - a) N (by omega) (by omega)) := by
        rw [← dyadicAngle_supplement hF hDrop ha0 ha, supplement_lt_iff]; exact hsc1 ▸ hlt₁
      have h3 : ALt C (dyad b N hb0 hb) := by
        rcases Nat.eq_or_lt_of_le (by omega : 2 ^ (N + 1) - a ≤ b) with heq | hlt
        · cases heq; exact ltTrans hltC_supp h1
        · exact ltTrans (ltTrans hltC_supp h1) ((dLtIff _ _ _ _).mpr hlt)
      exact ltIrrefl C (ltTrans h3 (hsc2 ▸ hlt₂))
    rw [hrat]; exact magCutLe (Nat.add_pos_left ha0 _) hlt_sum (sumLt (dAdd ha0 hb0 hlt_sum) h
      (Or.inr (hsc1 ▸ hlt₁)) (Or.inr (hsc2 ▸ hlt₂)) (Or.inl (hsc1 ▸ hlt₁)))

/-- **Euclid Common Notion 3 (Subtractivity of angle measure)** (`Eucl.tex` Section 7). -/
theorem angleMagnitude_sub {A C D : AC} (h : ASum A C D) : mag C = mag D - mag A := by
  linarith [angleMagnitude_add hF hDrop h]

/-- **Euclid Common Notions 1 & 4 (Congruent angles have equal magnitude)** (`Eucl.tex` §7). -/
theorem angleMagnitude_of_angleCong {a b c a' b' c' : P}
    {ha : propAng a b c} {ha' : propAng a' b' c'} (hcong : angCong a b c a' b' c') :
    mag (AngleClass.mk' hF hDrop ha) = mag (AngleClass.mk' hF hDrop ha') := by rw [sndA hcong]

/-- An angle class `A` is **infinitesimal** if `A < R / 2^n` for every `n ≥ 1` (`Eucl.tex` §7). -/
@[expose] def IsInfinitesimalAngle (A : AC) : Prop := ∀ n : ℕ, ALt A (uDyad (n + 1))

/-- Definitional expansion of `IsInfinitesimalAngle`. -/
lemma isInfinitesimalAngle_def (A : AC) :
    IsInfinitesimalAngle hF hDrop A = (∀ n : ℕ, ALt A (uDyad (n + 1))) := rfl

/-- Characterization of `IsInfinitesimalAngle`. -/
@[simp, grind =] lemma isInfinitesimalAngle_iff (A : AC) :
    IsInfinitesimalAngle hF hDrop A ↔ ∀ n : ℕ, ALt A (uDyad (n + 1)) := Iff.rfl

/-- An angle class has magnitude `0°` if and only if it is infinitesimal (`Eucl.tex` §7). -/
theorem angleMagnitude_eq_zero_iff_infinitesimal (A : AC) :
    mag A = 0 ↔ IsInfinitesimalAngle hF hDrop A := by
  refine ⟨fun hzero n ↦ ?_, fun hinf ↦ ?_⟩
  · by_contra hnot; have hhalf_lt := (angleHalf_spec hF hDrop (uDyad (n + 1))).lt_left hF hDrop
    have hlt1 : 1 < 2 ^ (n + 2 + 1) := Nat.one_lt_two_pow (by omega)
    have hlt2 : ALt (dyad 1 (n + 2) Nat.zero_lt_one hlt1) A := by
      rw [dLt2 Nat.zero_lt_one (Nat.one_lt_two_pow (by omega)), (dLev (n + 2)).one]
      rcases angleLe_of_not_lt hF hDrop hnot with rfl | h; exacts [hhalf_lt, ltTrans hhalf_lt h]
    have hpos : (0 : ℝ) < ((1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 2 + 1) * 180 := by positivity
    linarith [magCutLe Nat.zero_lt_one hlt1 hlt2]
  · apply le_antisymm _ (magIcc A).1; refine csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_
    rintro q (rfl | ⟨m, n, hm0, hm, rfl, hlt⟩)
    · exact le_rfl
    · exfalso; have h1_le : ALe (uDyad (n + 1)) (dyad m n hm0 hm) := by
        rw [← dyadicAngle_scale hF hDrop hm0 hm, ← (dLev (n + 1)).one,
          ← dyadicAngle_lt_two_pow hF hDrop (n := n + 1) Nat.zero_lt_one
            (Nat.one_lt_two_pow (by omega))]
        exact Or.inr ((dLtIff _ _ _ _).mpr (by omega))
      exact ltIrrefl A (ltTrans (hinf n) (h1_le.elim (fun h ↦ h ▸ hlt) (fun h ↦ ltTrans h hlt)))

local notation "magZeroIff" => angleMagnitude_eq_zero_iff_infinitesimal hF hDrop

/-- The supplement of an infinitesimal angle has magnitude `180°` (`Eucl.tex` Section 7). -/
theorem angleMagnitude_supplement_of_infinitesimal {A : AC}
    (hinf : IsInfinitesimalAngle hF hDrop A) :
    mag (supp A) = 180 := by rw [angleMagnitude_supplement, (magZeroIff A).mpr hinf]; norm_num

/-- If neither `A` nor its supplement is infinitesimal, then `0 < μ(A) < 180` (`Eucl.tex` §7). -/
theorem angleMagnitude_pos_and_lt_180_of_not_infinitesimal {A : AC}
    (h1 : ¬ IsInfinitesimalAngle hF hDrop A) (h2 : ¬ IsInfinitesimalAngle hF hDrop (supp A)) :
    0 < mag A ∧ mag A < 180 :=
  ⟨lt_of_le_of_ne (magIcc A).1 fun h ↦ h1 ((magZeroIff A).mp h.symm),
   lt_of_le_of_ne (magIcc A).2 fun h ↦ h2 ((magZeroIff (supp A)).mp
     (by rw [angleMagnitude_supplement, h]; norm_num))⟩

/-- Equal magnitude iff equal or differing by an infinitesimal (`Eucl.tex` Section 7). -/
theorem angleMagnitude_eq_iff_infinitesimal_diff (A C : AC) :
    mag A = mag C ↔ A = C ∨ (∃ D : AC, ASum A D C ∧ IsInfinitesimalAngle hF hDrop D) ∨
      (∃ D : AC, ASum C D A ∧ IsInfinitesimalAngle hF hDrop D) := by
  have hdiff : ∀ {X Y : AC}, ALt X Y → mag X = mag Y →
      ∃ D : AC, ASum X D Y ∧ IsInfinitesimalAngle hF hDrop D := fun {X Y} hlt heq ↦ by
    obtain ⟨D, hD, _⟩ := existsUnique_angle_sub hF hDrop hlt
    exact ⟨D, hD, (magZeroIff D).mp (by linarith [angleMagnitude_add hF hDrop hD])⟩
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases ltTri A C with hlt | rfl | hgt
    exacts [Or.inr (Or.inl (hdiff hlt heq)), Or.inl rfl, Or.inr (Or.inr (hdiff hgt heq.symm))]
  · rintro (rfl | ⟨D, hD, hinf⟩ | ⟨D, hD, hinf⟩)
    exacts [rfl, by linarith [angleMagnitude_add hF hDrop hD, (magZeroIff D).mpr hinf],
      by linarith [angleMagnitude_add hF hDrop hD, (magZeroIff D).mpr hinf]]

end AngleBisectionAndMagnitude

end Papers.arxiv_2501_17406

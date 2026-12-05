module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Armstrong-Goodall, Yvain Bruned,
   "Birkhoff normal form via decorated trees", arXiv:2505.04547 (arXiv:2505.04547v1),
   https://arxiv.org/abs/2505.04547. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04547.MonomialEval

/-!
# Concrete `d = 1` Fourier Coefficient Evaluations for Cubic NLS

Provides integer-pair reduced exact rational evaluations of `evalF1Q`, `evalH1NrQ`, `evalH1ResQ`,
`evalH0Q`, `evalF2Q`, `evalC4Q`, `evalF3Q`, and iterated Poisson-bracket kernels on explicit
quartic, sextic, and octic `d = 1` monomials (`m4`, `m_res6`, `m_nr6`, `m_res8`, and `m8_l`),
under standard Lean axioms.

## Main declarations

* `evalF1Q_m4`, `evalH1NrQ_m4`, `evalH0Q_m_res6`, `evalH1ResQ_m_res6`, `listPhase1_m_res6`,
  `evalH0Q_m_nr6`, `evalH1ResQ_m_nr6`, `listPhase1_m_nr6`, `evalH1F1Q_m_nr6`,
  `evalH0F1_F1Q_m_nr6`, `evalF2Q_m_nr6`, `evalH1F1Q_m_res6`, `evalH0F1_F1Q_m_res6`: exact quartic
  and sextic evaluations.
* `evalH1F1_F1Q_m_res8`, `evalH1ResF2Q_m_res8`, `evalH0F1_F1_F1Q_m_res8`, `evalC4Q_m_res8`: exact
  octic evaluations on `m_res8 = u₀² u₁² ū₀² ū₁²`.
* `listPhase1_m8l`, `evalH1F1_F1Q_m8l`, `evalH1ResF2Q_m8l`, `evalH0F1_F1_F1Q_m8l`,
  `evalH0F1_F2Q_m8l`, `evalH1ResF2HalfQ_m8l`, `evalH0F1_F2HalfQ_m8l`, `evalC4Q_m8l`, `evalF3Q_m8l`:
  exact octic evaluations on `m8_l = u₁⁴ ū₀³ ū₄`.
-/

public section

namespace Papers.arxiv_2505_04547

open scoped BigOperators

private def pairOfRat (p : ℤ × ℤ) : ℚ := (p.1 : ℚ) / (p.2 : ℚ)

private def pairAdd (a b : ℤ × ℤ) : ℤ × ℤ :=
  if a.1 = 0 ∨ a.2 = 0 then b
  else if b.1 = 0 ∨ b.2 = 0 then a
  else (a.1 * b.2 + b.1 * a.2, a.2 * b.2)

private def pairSub (a b : ℤ × ℤ) : ℤ × ℤ := pairAdd a (-b.1, b.2)

private def pairMul (a b : ℤ × ℤ) : ℤ × ℤ :=
  if a.1 = 0 ∨ b.1 = 0 then (0, 1) else (a.1 * b.1, a.2 * b.2)

private lemma pairOfRat_add (a b : ℤ × ℤ) :
    pairOfRat (pairAdd a b) = pairOfRat a + pairOfRat b := by
  dsimp only [pairAdd, pairOfRat]
  by_cases ha : a.1 = 0 ∨ a.2 = 0
  · rcases ha with h | h <;> simp [h, Int.cast_zero, zero_div, div_zero]
  · by_cases hb : b.1 = 0 ∨ b.2 = 0
    · rcases hb with h | h <;> simp [ha, h, Int.cast_zero, zero_div, div_zero]
    · push Not at ha hb
      have h1 : (a.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha.2
      have h2 : (b.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb.2
      simp only [ha, hb, false_or, ↓reduceIte]
      push_cast; field_simp

private lemma pairOfRat_sub (a b : ℤ × ℤ) :
    pairOfRat (pairSub a b) = pairOfRat a - pairOfRat b := by
  rw [pairSub, pairOfRat_add]; dsimp only [pairOfRat]; push_cast; ring

private lemma pairOfRat_mul (a b : ℤ × ℤ) :
    pairOfRat (pairMul a b) = pairOfRat a * pairOfRat b := by
  dsimp only [pairMul, pairOfRat]
  split_ifs with h
  · rcases h with h | h <;> simp [h]
  · push_cast; ring

private lemma pairOfRat_foldl_add (l : List (ℤ × ℤ)) (acc : ℤ × ℤ) :
    pairOfRat (l.foldl pairAdd acc) = pairOfRat acc + (l.map pairOfRat).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons p _ ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, pairOfRat_add]; ring

private def evalH1Num (a b : List ℤ) : ℤ :=
  match sortInt a, sortInt b with
  | [x₁, x₂], [y₁, y₂] =>
    if x₁ + x₂ == y₁ + y₂ then (if x₁ == x₂ then 1 else 2) * (if y₁ == y₂ then 1 else 2) else 0
  | _, _ => 0

private def pairH1 (a b : List ℤ) : ℤ × ℤ :=
  let n := evalH1Num a b
  if n = 0 then (0, 1) else (n, 4)

private def pairH1Res (a b : List ℤ) : ℤ × ℤ :=
  if listPhase1 a b == 0 then pairH1 a b else (0, 1)

private def pairH0F1 (a b : List ℤ) : ℤ × ℤ :=
  if listPhase1 a b == 0 then (0, 1) else
    let p := pairH1 a b
    (-p.1, p.2)

private def pairF1 (a b : List ℤ) : ℤ × ℤ :=
  let ph := listPhase1 a b
  if ph = 0 then (0, 1)
  else let n := evalH1Num a b
    if n = 0 then (0, 1) else (n, 2 * ph)

private lemma match_h1_eq_pairOfRat (sa sb : List ℤ) :
    (match sa, sb with
    | [x₁, x₂], [y₁, y₂] =>
      if x₁ + x₂ == y₁ + y₂ then
        (((if x₁ == x₂ then 1 else 2) * (if y₁ == y₂ then 1 else 2) : ℕ) : ℚ) / 4
      else 0
    | _, _ => 0) =
    pairOfRat (let n := match sa, sb with
      | [x₁, x₂], [y₁, y₂] =>
        if x₁ + x₂ == y₁ + y₂ then (if x₁ == x₂ then 1 else 2) * (if y₁ == y₂ then 1 else 2)
        else 0
      | _, _ => 0;
      if n = 0 then (0, 1) else (n, 4)) := by
  dsimp only [pairOfRat]
  rcases sa with _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩ <;>
    rcases sb with _ | ⟨y₁, _ | ⟨y₂, _ | _⟩⟩ <;>
    try (simp; done)
  simp only [beq_iff_eq]; split_ifs <;> simp_all

private lemma evalH1Q_eq_pairOfRat (a b : List ℤ) : evalH1Q a b = pairOfRat (pairH1 a b) := by
  rw [evalH1Q_def]
  exact match_h1_eq_pairOfRat (sortInt a) (sortInt b)

private lemma evalH1ResQ_eq_pairOfRat (a b : List ℤ) :
    evalH1ResQ a b = pairOfRat (pairH1Res a b) := by
  rw [evalH1ResQ_def]; dsimp only [pairH1Res]; rw [evalH1Q_eq_pairOfRat]
  simp only [beq_iff_eq]; split_ifs <;> simp [pairOfRat]

private lemma evalH0F1Q_eq_pairOfRat (a b : List ℤ) :
    evalH0F1Q a b = pairOfRat (pairH0F1 a b) := by
  rw [evalH0F1Q_eq_neg_evalH1NrQ, evalH1NrQ_def, evalH1Q_eq_pairOfRat]
  dsimp only [pairH0F1, pairOfRat]; simp only [beq_iff_eq]
  by_cases hp : listPhase1 a b = 0
  · simp [hp]
  · simp [hp]; ring

private lemma evalF1Q_eq_pairOfRat (a b : List ℤ) : evalF1Q a b = pairOfRat (pairF1 a b) := by
  rw [evalF1Q_def]; dsimp only [pairF1, pairOfRat]
  rw [evalH1Q_eq_pairOfRat, pairOfRat]; dsimp only [pairH1]
  by_cases hp : listPhase1 a b = 0 <;> by_cases hn : evalH1Num a b = 0 <;>
    simp [hp, hn]
  have hpc : (listPhase1 a b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp
  field_simp; ring

private def evalBracketPair (df : ℕ) (pF pG : List ℤ → List ℤ → ℤ × ℤ) (a b : List ℤ) : ℤ × ℤ :=
  ((canonSplitsOfDeg (df - 1) a b).map fun x ↦
    let k₁ := x.2.1.sum - x.1.1.sum
    let k₂ := x.1.1.sum - x.2.1.sum
    let c₁ : ℤ × ℤ := (((x.1.1.count k₁ + 1 : ℕ) : ℤ) * ((x.2.2.count k₁ + 1 : ℕ) : ℤ), 1)
    let c₂ : ℤ × ℤ := (((x.2.1.count k₂ + 1 : ℕ) : ℤ) * ((x.1.2.count k₂ + 1 : ℕ) : ℤ), 1)
    pairSub (pairMul c₁ (pairMul (pF (k₁ :: x.1.1) x.2.1) (pG x.1.2 (k₁ :: x.2.2))))
      (pairMul c₂ (pairMul (pF x.1.1 (k₂ :: x.2.1)) (pG (k₂ :: x.1.2) x.2.2)))).foldl
    pairAdd (0, 1)

private lemma evalBracketQ_eq_pairOfRat {df : ℕ} {evF evG : List ℤ → List ℤ → ℚ}
    {pF pG : List ℤ → List ℤ → ℤ × ℤ} {a b : List ℤ}
    (hF : ∀ x ∈ canonSplitsOfDeg (df - 1) a b,
      (evF ((x.2.1.sum - x.1.1.sum) :: x.1.1) x.2.1 =
          pairOfRat (pF ((x.2.1.sum - x.1.1.sum) :: x.1.1) x.2.1) ∨
        evG x.1.2 ((x.2.1.sum - x.1.1.sum) :: x.2.2) = 0 ∧
          pG x.1.2 ((x.2.1.sum - x.1.1.sum) :: x.2.2) = (0, 1)) ∧
      (evF x.1.1 ((x.1.1.sum - x.2.1.sum) :: x.2.1) =
          pairOfRat (pF x.1.1 ((x.1.1.sum - x.2.1.sum) :: x.2.1)) ∨
        evG ((x.1.1.sum - x.2.1.sum) :: x.1.2) x.2.2 = 0 ∧
          pG ((x.1.1.sum - x.2.1.sum) :: x.1.2) x.2.2 = (0, 1)))
    (hG : ∀ x ∈ canonSplitsOfDeg (df - 1) a b,
      (evG x.1.2 ((x.2.1.sum - x.1.1.sum) :: x.2.2) =
          pairOfRat (pG x.1.2 ((x.2.1.sum - x.1.1.sum) :: x.2.2)) ∨
        evF ((x.2.1.sum - x.1.1.sum) :: x.1.1) x.2.1 = 0 ∧
          pF ((x.2.1.sum - x.1.1.sum) :: x.1.1) x.2.1 = (0, 1)) ∧
      (evG ((x.1.1.sum - x.2.1.sum) :: x.1.2) x.2.2 =
          pairOfRat (pG ((x.1.1.sum - x.2.1.sum) :: x.1.2) x.2.2) ∨
        evF x.1.1 ((x.1.1.sum - x.2.1.sum) :: x.2.1) = 0 ∧
          pF x.1.1 ((x.1.1.sum - x.2.1.sum) :: x.2.1) = (0, 1))) :
    evalBracketQ df evF evG a b = pairOfRat (evalBracketPair df pF pG a b) := by
  rw [evalBracketPair, pairOfRat_foldl_add, List.map_map]
  simp only [pairOfRat, Int.cast_zero, Int.cast_one, zero_div, zero_add]
  rw [evalBracketQ_def]
  refine congrArg List.sum (List.map_congr_left fun x hx ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [pairOfRat_sub, pairOfRat_mul, pairOfRat_mul, pairOfRat_mul, pairOfRat_mul]
  obtain ⟨hF1, hF2⟩ := hF x hx; obtain ⟨hG1, hG2⟩ := hG x hx
  have ht1 : evF ((x.2.1.sum - x.1.1.sum) :: x.1.1) x.2.1 *
      evG x.1.2 ((x.2.1.sum - x.1.1.sum) :: x.2.2) =
      pairOfRat (pF ((x.2.1.sum - x.1.1.sum) :: x.1.1) x.2.1) *
        pairOfRat (pG x.1.2 ((x.2.1.sum - x.1.1.sum) :: x.2.2)) := by
    rcases hF1 with hF1 | ⟨h0, hp0⟩
    · rcases hG1 with hG1 | ⟨h0, hp0⟩
      · rw [hF1, hG1]
      · rw [h0, hp0]; simp [pairOfRat]
    · rw [h0, hp0]; simp [pairOfRat]
  have ht2 : evF x.1.1 ((x.1.1.sum - x.2.1.sum) :: x.2.1) *
      evG ((x.1.1.sum - x.2.1.sum) :: x.1.2) x.2.2 =
      pairOfRat (pF x.1.1 ((x.1.1.sum - x.2.1.sum) :: x.2.1)) *
        pairOfRat (pG ((x.1.1.sum - x.2.1.sum) :: x.1.2) x.2.2) := by
    rcases hF2 with hF2 | ⟨h0, hp0⟩
    · rcases hG2 with hG2 | ⟨h0, hp0⟩
      · rw [hF2, hG2]
      · rw [h0, hp0]; simp [pairOfRat]
    · rw [h0, hp0]; simp [pairOfRat]
  change (((x.1.1.count (x.2.1.sum - x.1.1.sum) + 1 : ℕ) : ℚ) *
      ((x.2.2.count (x.2.1.sum - x.1.1.sum) + 1 : ℕ) : ℚ) *
      evF ((x.2.1.sum - x.1.1.sum) :: x.1.1) x.2.1 *
      evG x.1.2 ((x.2.1.sum - x.1.1.sum) :: x.2.2) -
    ((x.2.1.count (x.1.1.sum - x.2.1.sum) + 1 : ℕ) : ℚ) *
      ((x.1.2.count (x.1.1.sum - x.2.1.sum) + 1 : ℕ) : ℚ) *
      evF x.1.1 ((x.1.1.sum - x.2.1.sum) :: x.2.1) *
      evG ((x.1.1.sum - x.2.1.sum) :: x.1.2) x.2.2) =
    pairOfRat ((((x.1.1.count (x.2.1.sum - x.1.1.sum) + 1 : ℕ) : ℤ) *
        ((x.2.2.count (x.2.1.sum - x.1.1.sum) + 1 : ℕ) : ℤ), 1)) *
      (pairOfRat (pF ((x.2.1.sum - x.1.1.sum) :: x.1.1) x.2.1) *
        pairOfRat (pG x.1.2 ((x.2.1.sum - x.1.1.sum) :: x.2.2))) -
    pairOfRat ((((x.2.1.count (x.1.1.sum - x.2.1.sum) + 1 : ℕ) : ℤ) *
        ((x.1.2.count (x.1.1.sum - x.2.1.sum) + 1 : ℕ) : ℤ), 1)) *
      (pairOfRat (pF x.1.1 ((x.1.1.sum - x.2.1.sum) :: x.2.1)) *
        pairOfRat (pG ((x.1.1.sum - x.2.1.sum) :: x.1.2) x.2.2))
  simp only [pairOfRat, Int.cast_one, Int.cast_mul, Int.cast_natCast, div_one] at ht1 ht2 ⊢
  rw [mul_assoc, mul_assoc, ht1, mul_assoc, mul_assoc, ht2]; ring

private lemma evalBracketQ_eq_pairOfRat_global {df : ℕ} {evF evG : List ℤ → List ℤ → ℚ}
    {pF pG : List ℤ → List ℤ → ℤ × ℤ} (hF : ∀ l r, evF l r = pairOfRat (pF l r))
    (hG : ∀ l r, evG l r = pairOfRat (pG l r)) (a b : List ℤ) :
    evalBracketQ df evF evG a b = pairOfRat (evalBracketPair df pF pG a b) :=
  evalBracketQ_eq_pairOfRat (fun _ _ ↦ ⟨Or.inl (hF _ _), Or.inl (hF _ _)⟩)
    (fun _ _ ↦ ⟨Or.inl (hG _ _), Or.inl (hG _ _)⟩)

private lemma rat_of_pair {p q : ℤ × ℤ} {r : ℚ} (hp : p = q)
    (hr : (q.1 : ℚ) / (q.2 : ℚ) = r) : pairOfRat p = r := by
  subst hp; exact hr

private theorem evalH1F1Q_eq_of_pair {a b : List ℤ} {q : ℤ × ℤ} {r : ℚ}
    (hp : evalBracketPair 4 pairH1 pairF1 a b = q) (hr : (q.1 : ℚ) / (q.2 : ℚ) = r) :
    evalH1F1Q a b = r := by
  rw [evalH1F1Q_def, evalBracketQ_eq_pairOfRat_global evalH1Q_eq_pairOfRat evalF1Q_eq_pairOfRat]
  exact rat_of_pair hp hr

private theorem evalH0F1_F1Q_eq_of_pair {a b : List ℤ} {q : ℤ × ℤ} {r : ℚ}
    (hp : evalBracketPair 4 pairH0F1 pairF1 a b = q) (hr : (q.1 : ℚ) / (q.2 : ℚ) = r) :
    evalH0F1_F1Q a b = r := by
  rw [evalH0F1_F1Q_def,
    evalBracketQ_eq_pairOfRat_global evalH0F1Q_eq_pairOfRat evalF1Q_eq_pairOfRat]
  exact rat_of_pair hp hr

/-- Concrete evaluation of `F₁` on `m4 = u₁ u_{-1} ū₀²`. -/
@[simp] theorem evalF1Q_m4 : evalF1Q [1, -1] [0, 0] = 1 / 2 := by
  rw [evalF1Q_eq_pairOfRat]
  exact rat_of_pair (by decide : pairF1 [1, -1] [0, 0] = (2, 4)) (by norm_num)

/-- Concrete evaluation of `H₁^{non-res} / I` on `m4 = u₁ u_{-1} ū₀²`. -/
@[simp] theorem evalH1NrQ_m4 : evalH1NrQ [1, -1] [0, 0] = 1 / 2 := by
  rw [evalH1NrQ_def, evalH1Q_eq_pairOfRat]
  have hp : listPhase1 [1, -1] [0, 0] ≠ 0 := by decide
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
  exact rat_of_pair (by decide : pairH1 [1, -1] [0, 0] = (2, 4)) (by norm_num)

/-- Concrete evaluation of `H₀ / I` on `m_res6 = u₀² u₁ ū₀² ū₁`. -/
@[simp] theorem evalH0Q_m_res6 : evalH0Q [0, 0, 1] [0, 0, 1] = 0 := by
  rw [evalH0Q_def]

/-- Concrete evaluation of `H₁^{res} / I` on `m_res6 = u₀² u₁ ū₀² ū₁`. -/
@[simp] theorem evalH1ResQ_m_res6 : evalH1ResQ [0, 0, 1] [0, 0, 1] = 0 := by
  rw [evalH1ResQ_eq_pairOfRat]
  exact rat_of_pair (by decide : pairH1Res [0, 0, 1] [0, 0, 1] = (0, 1)) (by norm_num)

/-- Dispersion phase of `m_res6 = u₀² u₁ ū₀² ū₁`. -/
@[simp] theorem listPhase1_m_res6 : listPhase1 [0, 0, 1] [0, 0, 1] = 0 := by decide

/-- Concrete evaluation of `H₀ / I` on `m_nr6 = u₀³ ū_{-1} ū₀ ū₁`. -/
@[simp] theorem evalH0Q_m_nr6 : evalH0Q [0, 0, 0] [-1, 0, 1] = 0 := by
  rw [evalH0Q_def]

/-- Concrete evaluation of `H₁^{res} / I` on `m_nr6 = u₀³ ū_{-1} ū₀ ū₁`. -/
@[simp] theorem evalH1ResQ_m_nr6 : evalH1ResQ [0, 0, 0] [-1, 0, 1] = 0 := by
  rw [evalH1ResQ_eq_pairOfRat]
  exact rat_of_pair (by decide : pairH1Res [0, 0, 0] [-1, 0, 1] = (0, 1)) (by norm_num)

/-- Dispersion phase of `m_nr6 = u₀³ ū_{-1} ū₀ ū₁`. -/
@[simp] theorem listPhase1_m_nr6 : listPhase1 [0, 0, 0] [-1, 0, 1] = -2 := by decide

/-- Dispersion phase of `m8_l = u₁⁴ ū₀³ ū₄`. -/
@[simp] theorem listPhase1_m8l : listPhase1 [1, 1, 1, 1] [0, 0, 0, 4] = -12 := by decide

private theorem evalH1F1Q_d6_01 : evalH1F1Q [-2, 1, 1] [0, 0, 0] = -9 / 16 :=
  evalH1F1Q_eq_of_pair
    (by decide : evalBracketPair 4 pairH1 pairF1 [-2, 1, 1] [0, 0, 0] = (294912, -524288))
    (by norm_num)
private theorem evalH1F1Q_d6_02 : evalH1F1Q [-1, 1, 1] [0, 0, 1] = -1 / 2 :=
  evalH1F1Q_eq_of_pair
    (by decide : evalBracketPair 4 pairH1 pairF1 [-1, 1, 1] [0, 0, 1] = (8, -16))
    (by norm_num)

/-- Concrete evaluation of `{H₁, F₁} / I` on `m_nr6`. -/
@[simp] theorem evalH1F1Q_m_nr6 : evalH1F1Q [0, 0, 0] [-1, 0, 1] = -1 / 2 :=
  evalH1F1Q_eq_of_pair
    (by decide : evalBracketPair 4 pairH1 pairF1 [0, 0, 0] [-1, 0, 1] = (8, -16))
    (by norm_num)

private theorem evalH1F1Q_d6_04 : evalH1F1Q [0, 0, 1] [-1, 1, 1] = -1 / 2 :=
  evalH1F1Q_eq_of_pair
    (by decide : evalBracketPair 4 pairH1 pairF1 [0, 0, 1] [-1, 1, 1] = (-1048576, 2097152))
    (by norm_num)

/-- Concrete evaluation of `{H₁, F₁} / I` on `m_res6`. -/
@[simp] theorem evalH1F1Q_m_res6 : evalH1F1Q [0, 0, 1] [0, 0, 1] = -1 / 2 :=
  evalH1F1Q_eq_of_pair
    (by decide : evalBracketPair 4 pairH1 pairF1 [0, 0, 1] [0, 0, 1] = (128, -256))
    (by norm_num)

private theorem evalH1F1Q_d6_06 : evalH1F1Q [0, 0, 2] [0, 1, 1] = -1 / 2 :=
  evalH1F1Q_eq_of_pair
    (by decide : evalBracketPair 4 pairH1 pairF1 [0, 0, 2] [0, 1, 1] = (1048576, -2097152))
    (by norm_num)
private theorem evalH1F1Q_d6_07 : evalH1F1Q [0, 1, 1] [0, 0, 2] = -1 / 2 :=
  evalH1F1Q_eq_of_pair
    (by decide : evalBracketPair 4 pairH1 pairF1 [0, 1, 1] [0, 0, 2] = (-1048576, 2097152))
    (by norm_num)
private theorem evalH1F1Q_d6_08 : evalH1F1Q [0, 1, 1] [0, 1, 1] = -1 / 2 :=
  evalH1F1Q_eq_of_pair
    (by decide : evalBracketPair 4 pairH1 pairF1 [0, 1, 1] [0, 1, 1] = (128, -256))
    (by norm_num)
private theorem evalH1F1Q_d6_09 : evalH1F1Q [1, 1, 1] [-1, 0, 4] = -49 / 72 :=
  evalH1F1Q_eq_of_pair
    (by decide : evalBracketPair 4 pairH1 pairF1 [1, 1, 1] [-1, 0, 4] = (100352, -147456))
    (by norm_num)
private theorem evalH1F1Q_d6_10 : evalH1F1Q [1, 1, 1] [0, 0, 3] = -9 / 16 :=
  evalH1F1Q_eq_of_pair
    (by decide : evalBracketPair 4 pairH1 pairF1 [1, 1, 1] [0, 0, 3] = (-576, 1024))
    (by norm_num)
private theorem evalH1F1Q_d6_11 : evalH1F1Q [1, 1, 2] [0, 0, 4] = -175 / 144 :=
  evalH1F1Q_eq_of_pair
    (by decide :
      evalBracketPair 4 pairH1 pairF1 [1, 1, 2] [0, 0, 4] = (-27058293964800, 22265110462464))
    (by norm_num)

private theorem evalH0F1_F1Q_d6_01 : evalH0F1_F1Q [-2, 1, 1] [0, 0, 0] = 9 / 16 :=
  evalH0F1_F1Q_eq_of_pair
    (by decide : evalBracketPair 4 pairH0F1 pairF1 [-2, 1, 1] [0, 0, 0] = (-294912, -524288))
    (by norm_num)
private theorem evalH0F1_F1Q_d6_02 : evalH0F1_F1Q [-1, 1, 1] [0, 0, 1] = 3 / 4 :=
  evalH0F1_F1Q_eq_of_pair
    (by decide : evalBracketPair 4 pairH0F1 pairF1 [-1, 1, 1] [0, 0, 1] = (-384, -512))
    (by norm_num)

/-- Concrete evaluation of `{{H₀, F₁}, F₁} / I` on `m_nr6`. -/
@[simp] theorem evalH0F1_F1Q_m_nr6 : evalH0F1_F1Q [0, 0, 0] [-1, 0, 1] = 0 :=
  evalH0F1_F1Q_eq_of_pair
    (by decide : evalBracketPair 4 pairH0F1 pairF1 [0, 0, 0] [-1, 0, 1] = (0, 1))
    (by norm_num)

private theorem evalH0F1_F1Q_d6_04 : evalH0F1_F1Q [0, 0, 1] [-1, 1, 1] = 3 / 4 :=
  evalH0F1_F1Q_eq_of_pair
    (by decide : evalBracketPair 4 pairH0F1 pairF1 [0, 0, 1] [-1, 1, 1] = (-384, -512))
    (by norm_num)

/-- Concrete evaluation of `{{H₀, F₁}, F₁} / I` on `m_res6`. -/
@[simp] theorem evalH0F1_F1Q_m_res6 : evalH0F1_F1Q [0, 0, 1] [0, 0, 1] = 1 / 2 :=
  evalH0F1_F1Q_eq_of_pair
    (by decide : evalBracketPair 4 pairH0F1 pairF1 [0, 0, 1] [0, 0, 1] = (-128, -256))
    (by norm_num)

private theorem evalH0F1_F1Q_d6_06 : evalH0F1_F1Q [0, 0, 2] [0, 1, 1] = 3 / 4 :=
  evalH0F1_F1Q_eq_of_pair
    (by decide : evalBracketPair 4 pairH0F1 pairF1 [0, 0, 2] [0, 1, 1] = (-384, -512))
    (by norm_num)
private theorem evalH0F1_F1Q_d6_07 : evalH0F1_F1Q [0, 1, 1] [0, 0, 2] = 3 / 4 :=
  evalH0F1_F1Q_eq_of_pair
    (by decide : evalBracketPair 4 pairH0F1 pairF1 [0, 1, 1] [0, 0, 2] = (-384, -512))
    (by norm_num)
private theorem evalH0F1_F1Q_d6_08 : evalH0F1_F1Q [0, 1, 1] [0, 1, 1] = 1 / 2 :=
  evalH0F1_F1Q_eq_of_pair
    (by decide : evalBracketPair 4 pairH0F1 pairF1 [0, 1, 1] [0, 1, 1] = (-128, -256))
    (by norm_num)
private theorem evalH0F1_F1Q_d6_09 : evalH0F1_F1Q [1, 1, 1] [-1, 0, 4] = 49 / 72 :=
  evalH0F1_F1Q_eq_of_pair
    (by decide : evalBracketPair 4 pairH0F1 pairF1 [1, 1, 1] [-1, 0, 4] = (-100352, -147456))
    (by norm_num)
private theorem evalH0F1_F1Q_d6_10 : evalH0F1_F1Q [1, 1, 1] [0, 0, 3] = 9 / 16 :=
  evalH0F1_F1Q_eq_of_pair
    (by decide : evalBracketPair 4 pairH0F1 pairF1 [1, 1, 1] [0, 0, 3] = (576, 1024))
    (by norm_num)
private theorem evalH0F1_F1Q_d6_11 : evalH0F1_F1Q [1, 1, 2] [0, 0, 4] = 175 / 144 :=
  evalH0F1_F1Q_eq_of_pair
    (by decide :
      evalBracketPair 4 pairH0F1 pairF1 [1, 1, 2] [0, 0, 4] = (27058293964800, 22265110462464))
    (by norm_num)

/-- Concrete evaluation of `F₂` on `m_nr6 = u₀³ ū_{-1} ū₀ ū₁`. -/
@[simp] theorem evalF2Q_m_nr6 : evalF2Q [0, 0, 0] [-1, 0, 1] = 1 / 2 := by
  rw [evalF2Q_def, evalC3Q_def, listPhase1_m_nr6, evalH1F1Q_m_nr6, evalH0F1_F1Q_m_nr6]
  norm_num

private def lookupTab (tab : List ((List ℤ × List ℤ) × ℤ × ℤ)) (a b : List ℤ) : ℤ × ℤ :=
  match tab.find? (fun e ↦ e.1 == (sortInt a, sortInt b)) with
  | some (_, p) => p
  | none => (0, 1)

private def tabH1F1 : List ((List ℤ × List ℤ) × ℤ × ℤ) :=
  [(([-2, 1, 1], [0, 0, 0]), (-9, 16)), (([-1, 1, 1], [0, 0, 1]), (-1, 2)),
   (([0, 0, 0], [-1, 0, 1]), (-1, 2)), (([0, 0, 1], [-1, 1, 1]), (-1, 2)),
   (([0, 0, 1], [0, 0, 1]), (-1, 2)), (([0, 0, 2], [0, 1, 1]), (-1, 2)),
   (([0, 1, 1], [0, 0, 2]), (-1, 2)), (([0, 1, 1], [0, 1, 1]), (-1, 2)),
   (([1, 1, 1], [-1, 0, 4]), (-49, 72)), (([1, 1, 1], [0, 0, 3]), (-9, 16)),
   (([1, 1, 2], [0, 0, 4]), (-175, 144))]

private def tabH0F1_F1 : List ((List ℤ × List ℤ) × ℤ × ℤ) :=
  [(([-2, 1, 1], [0, 0, 0]), (9, 16)), (([-1, 1, 1], [0, 0, 1]), (3, 4)),
   (([0, 0, 0], [-1, 0, 1]), (0, 1)), (([0, 0, 1], [-1, 1, 1]), (3, 4)),
   (([0, 0, 1], [0, 0, 1]), (1, 2)), (([0, 0, 2], [0, 1, 1]), (3, 4)),
   (([0, 1, 1], [0, 0, 2]), (3, 4)), (([0, 1, 1], [0, 1, 1]), (1, 2)),
   (([1, 1, 1], [-1, 0, 4]), (49, 72)), (([1, 1, 1], [0, 0, 3]), (9, 16)),
   (([1, 1, 2], [0, 0, 4]), (175, 144))]

private def tabF2 : List ((List ℤ × List ℤ) × ℤ × ℤ) :=
  [(([-2, 1, 1], [0, 0, 0]), (-3, 32)), (([-1, 1, 1], [0, 0, 1]), (-1, 8)),
   (([0, 0, 0], [-1, 0, 1]), (1, 2)), (([0, 0, 1], [-1, 1, 1]), (1, 8)),
   (([0, 0, 1], [0, 0, 1]), (0, 1)), (([0, 0, 2], [0, 1, 1]), (-1, 8)),
   (([0, 1, 1], [0, 0, 2]), (1, 8)), (([0, 1, 1], [0, 1, 1]), (0, 1)),
   (([1, 1, 1], [-1, 0, 4]), (7, 144)), (([1, 1, 1], [0, 0, 3]), (3, 32)),
   (([1, 1, 2], [0, 0, 4]), (35, 288))]

private def tabF2Half : List ((List ℤ × List ℤ) × ℤ × ℤ) :=
  [(([-2, 1, 1], [0, 0, 0]), (-3, 16)), (([-1, 1, 1], [0, 0, 1]), (-1, 2)),
   (([0, 0, 0], [-1, 0, 1]), (1, 2)), (([0, 0, 1], [-1, 1, 1]), (1, 2)),
   (([0, 0, 1], [0, 0, 1]), (0, 1)), (([0, 0, 2], [0, 1, 1]), (-1, 2)),
   (([0, 1, 1], [0, 0, 2]), (1, 2)), (([0, 1, 1], [0, 1, 1]), (0, 1)),
   (([1, 1, 1], [-1, 0, 4]), (7, 72)), (([1, 1, 1], [0, 0, 3]), (3, 16)),
   (([1, 1, 2], [0, 0, 4]), (35, 144))]

private lemma evalTab_eq_lookup {f : List ℤ → List ℤ → ℚ}
    (hsort : ∀ l r, f (sortInt l) (sortInt r) = f l r)
    (tab : List ((List ℤ × List ℤ) × ℤ × ℤ))
    (hmem : ∀ e ∈ tab, f e.1.1 e.1.2 = pairOfRat e.2) :
    ∀ a b : List ℤ, (sortInt a, sortInt b) ∈ tab.map Prod.fst →
      f a b = pairOfRat (lookupTab tab a b) := by
  intro a b hm
  rw [← hsort a b]
  induction tab with
  | nil => simp at hm
  | cons hd tl ih =>
    simp only [lookupTab, List.find?_cons]
    by_cases hhit : (hd.1 == (sortInt a, sortInt b)) = true
    · rw [hhit]; dsimp only
      have heq : hd.1 = (sortInt a, sortInt b) := beq_iff_eq.mp hhit
      have hp := hmem hd List.mem_cons_self
      rw [heq] at hp; exact hp
    · have hfalse : (hd.1 == (sortInt a, sortInt b)) = false := Bool.eq_false_iff.mpr hhit
      rw [hfalse]; dsimp only
      simp only [List.map_cons, List.mem_cons] at hm
      rcases hm with h0 | hm'
      · exfalso; exact hhit (beq_iff_eq.mpr h0.symm)
      · exact ih (fun e he ↦ hmem e (List.mem_cons_of_mem _ he)) hm'

private lemma evalH1F1Q_tab : ∀ a b : List ℤ,
    (sortInt a, sortInt b) ∈ tabH1F1.map Prod.fst →
      evalH1F1Q a b = pairOfRat (lookupTab tabH1F1 a b) :=
  evalTab_eq_lookup evalH1F1Q_sort tabH1F1 fun e he ↦ by
    simp only [tabH1F1, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact evalH1F1Q_d6_01.trans (by norm_num [pairOfRat])
    · exact evalH1F1Q_d6_02.trans (by norm_num [pairOfRat])
    · exact evalH1F1Q_m_nr6.trans (by norm_num [pairOfRat])
    · exact evalH1F1Q_d6_04.trans (by norm_num [pairOfRat])
    · exact evalH1F1Q_m_res6.trans (by norm_num [pairOfRat])
    · exact evalH1F1Q_d6_06.trans (by norm_num [pairOfRat])
    · exact evalH1F1Q_d6_07.trans (by norm_num [pairOfRat])
    · exact evalH1F1Q_d6_08.trans (by norm_num [pairOfRat])
    · exact evalH1F1Q_d6_09.trans (by norm_num [pairOfRat])
    · exact evalH1F1Q_d6_10.trans (by norm_num [pairOfRat])
    · exact evalH1F1Q_d6_11.trans (by norm_num [pairOfRat])

private lemma evalH0F1_F1Q_tab : ∀ a b : List ℤ,
    (sortInt a, sortInt b) ∈ tabH0F1_F1.map Prod.fst →
      evalH0F1_F1Q a b = pairOfRat (lookupTab tabH0F1_F1 a b) :=
  evalTab_eq_lookup evalH0F1_F1Q_sort tabH0F1_F1 fun e he ↦ by
    simp only [tabH0F1_F1, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact evalH0F1_F1Q_d6_01.trans (by norm_num [pairOfRat])
    · exact evalH0F1_F1Q_d6_02.trans (by norm_num [pairOfRat])
    · exact evalH0F1_F1Q_m_nr6.trans (by norm_num [pairOfRat])
    · exact evalH0F1_F1Q_d6_04.trans (by norm_num [pairOfRat])
    · exact evalH0F1_F1Q_m_res6.trans (by norm_num [pairOfRat])
    · exact evalH0F1_F1Q_d6_06.trans (by norm_num [pairOfRat])
    · exact evalH0F1_F1Q_d6_07.trans (by norm_num [pairOfRat])
    · exact evalH0F1_F1Q_d6_08.trans (by norm_num [pairOfRat])
    · exact evalH0F1_F1Q_d6_09.trans (by norm_num [pairOfRat])
    · exact evalH0F1_F1Q_d6_10.trans (by norm_num [pairOfRat])
    · exact evalH0F1_F1Q_d6_11.trans (by norm_num [pairOfRat])

private lemma evalF2Q_of_vals {a b : List ℤ} {v1 v2 r : ℚ} {ph : ℤ}
    (hph : listPhase1 a b = ph) (h1 : evalH1F1Q a b = v1) (h2 : evalH0F1_F1Q a b = v2)
    (hr : (if ph ≠ 0 then (v1 + (1 / 2 : ℚ) * v2) / ((ph : ℚ) / 2) else 0) = r) :
    evalF2Q a b = r := by
  rw [evalF2Q_def, evalC3Q_def, hph, h1, h2]; exact hr

private lemma evalF2HalfQ_of_vals {a b : List ℤ} {v1 r : ℚ} {ph : ℤ}
    (hph : listPhase1 a b = ph) (h1 : evalH1F1Q a b = v1)
    (hr : (if ph ≠ 0 then v1 / ((ph : ℚ) / 2) else 0) = r) :
    evalF2HalfQ a b = r := by
  rw [evalF2HalfQ_def, hph, h1]; exact hr

private lemma evalF2Q_tab : ∀ a b : List ℤ,
    (sortInt a, sortInt b) ∈ tabF2.map Prod.fst →
      evalF2Q a b = pairOfRat (lookupTab tabF2 a b) :=
  evalTab_eq_lookup evalF2Q_sort tabF2 fun e he ↦ by
    simp only [tabF2, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact evalF2Q_of_vals (by decide : listPhase1 [-2, 1, 1] [0, 0, 0] = 6)
        evalH1F1Q_d6_01 evalH0F1_F1Q_d6_01 (by norm_num [pairOfRat])
    · exact evalF2Q_of_vals (by decide : listPhase1 [-1, 1, 1] [0, 0, 1] = 2)
        evalH1F1Q_d6_02 evalH0F1_F1Q_d6_02 (by norm_num [pairOfRat])
    · exact evalF2Q_m_nr6.trans (by norm_num [pairOfRat])
    · exact evalF2Q_of_vals (by decide : listPhase1 [0, 0, 1] [-1, 1, 1] = -2)
        evalH1F1Q_d6_04 evalH0F1_F1Q_d6_04 (by norm_num [pairOfRat])
    · exact evalF2Q_of_vals listPhase1_m_res6 evalH1F1Q_m_res6 evalH0F1_F1Q_m_res6
        (by norm_num [pairOfRat])
    · exact evalF2Q_of_vals (by decide : listPhase1 [0, 0, 2] [0, 1, 1] = 2)
        evalH1F1Q_d6_06 evalH0F1_F1Q_d6_06 (by norm_num [pairOfRat])
    · exact evalF2Q_of_vals (by decide : listPhase1 [0, 1, 1] [0, 0, 2] = -2)
        evalH1F1Q_d6_07 evalH0F1_F1Q_d6_07 (by norm_num [pairOfRat])
    · exact evalF2Q_of_vals (by decide : listPhase1 [0, 1, 1] [0, 1, 1] = 0)
        evalH1F1Q_d6_08 evalH0F1_F1Q_d6_08 (by norm_num [pairOfRat])
    · exact evalF2Q_of_vals (by decide : listPhase1 [1, 1, 1] [-1, 0, 4] = -14)
        evalH1F1Q_d6_09 evalH0F1_F1Q_d6_09 (by norm_num [pairOfRat])
    · exact evalF2Q_of_vals (by decide : listPhase1 [1, 1, 1] [0, 0, 3] = -6)
        evalH1F1Q_d6_10 evalH0F1_F1Q_d6_10 (by norm_num [pairOfRat])
    · exact evalF2Q_of_vals (by decide : listPhase1 [1, 1, 2] [0, 0, 4] = -10)
        evalH1F1Q_d6_11 evalH0F1_F1Q_d6_11 (by norm_num [pairOfRat])

private lemma evalF2HalfQ_tab : ∀ a b : List ℤ,
    (sortInt a, sortInt b) ∈ tabF2Half.map Prod.fst →
      evalF2HalfQ a b = pairOfRat (lookupTab tabF2Half a b) :=
  evalTab_eq_lookup evalF2HalfQ_sort tabF2Half fun e he ↦ by
    simp only [tabF2Half, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact evalF2HalfQ_of_vals (by decide : listPhase1 [-2, 1, 1] [0, 0, 0] = 6)
        evalH1F1Q_d6_01 (by norm_num [pairOfRat])
    · exact evalF2HalfQ_of_vals (by decide : listPhase1 [-1, 1, 1] [0, 0, 1] = 2)
        evalH1F1Q_d6_02 (by norm_num [pairOfRat])
    · exact evalF2HalfQ_of_vals listPhase1_m_nr6 evalH1F1Q_m_nr6 (by norm_num [pairOfRat])
    · exact evalF2HalfQ_of_vals (by decide : listPhase1 [0, 0, 1] [-1, 1, 1] = -2)
        evalH1F1Q_d6_04 (by norm_num [pairOfRat])
    · exact evalF2HalfQ_of_vals listPhase1_m_res6 evalH1F1Q_m_res6 (by norm_num [pairOfRat])
    · exact evalF2HalfQ_of_vals (by decide : listPhase1 [0, 0, 2] [0, 1, 1] = 2)
        evalH1F1Q_d6_06 (by norm_num [pairOfRat])
    · exact evalF2HalfQ_of_vals (by decide : listPhase1 [0, 1, 1] [0, 0, 2] = -2)
        evalH1F1Q_d6_07 (by norm_num [pairOfRat])
    · exact evalF2HalfQ_of_vals (by decide : listPhase1 [0, 1, 1] [0, 1, 1] = 0)
        evalH1F1Q_d6_08 (by norm_num [pairOfRat])
    · exact evalF2HalfQ_of_vals (by decide : listPhase1 [1, 1, 1] [-1, 0, 4] = -14)
        evalH1F1Q_d6_09 (by norm_num [pairOfRat])
    · exact evalF2HalfQ_of_vals (by decide : listPhase1 [1, 1, 1] [0, 0, 3] = -6)
        evalH1F1Q_d6_10 (by norm_num [pairOfRat])
    · exact evalF2HalfQ_of_vals (by decide : listPhase1 [1, 1, 2] [0, 0, 4] = -10)
        evalH1F1Q_d6_11 (by norm_num [pairOfRat])

private theorem evalBracket6_tab_eq {evF : List ℤ → List ℤ → ℚ}
    {tab : List ((List ℤ × List ℤ) × ℤ × ℤ)} {a b : List ℤ} {q : ℤ × ℤ} {r : ℚ}
    (htab : ∀ l r, (sortInt l, sortInt r) ∈ tab.map Prod.fst →
      evF l r = pairOfRat (lookupTab tab l r))
    (hguard : ((canonSplitsOfDeg 5 a b).all fun x ↦
      let k₁ := x.2.1.sum - x.1.1.sum
      let k₂ := x.1.1.sum - x.2.1.sum
      ((pairF1 x.1.2 (k₁ :: x.2.2) == (0, 1)) ||
        (sortInt (k₁ :: x.1.1), sortInt x.2.1) ∈ tab.map Prod.fst) &&
      ((pairF1 (k₂ :: x.1.2) x.2.2 == (0, 1)) ||
        (sortInt x.1.1, sortInt (k₂ :: x.2.1)) ∈ tab.map Prod.fst)) = true)
    (hp : evalBracketPair 6 (lookupTab tab) pairF1 a b = q)
    (hr : (q.1 : ℚ) / (q.2 : ℚ) = r) :
    evalBracketQ 6 evF evalF1Q a b = r := by
  have hg := List.all_eq_true.mp hguard
  rw [evalBracketQ_eq_pairOfRat (pF := lookupTab tab) (pG := pairF1)]
  · exact rat_of_pair hp hr
  · intro x hx
    have hxg := hg x hx
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hxg
    refine ⟨?_, ?_⟩
    · rcases hxg.1 with h0 | hm
      · right; exact ⟨by rw [evalF1Q_eq_pairOfRat, h0]; simp [pairOfRat], h0⟩
      · left; exact htab _ _ hm
    · rcases hxg.2 with h0 | hm
      · right; exact ⟨by rw [evalF1Q_eq_pairOfRat, h0]; simp [pairOfRat], h0⟩
      · left; exact htab _ _ hm
  · intro _ _
    exact ⟨Or.inl (evalF1Q_eq_pairOfRat _ _), Or.inl (evalF1Q_eq_pairOfRat _ _)⟩

private theorem evalBracket4_tab_eq {evF : List ℤ → List ℤ → ℚ} {pF : List ℤ → List ℤ → ℤ × ℤ}
    (hpF : ∀ l r, evF l r = pairOfRat (pF l r)) {evG : List ℤ → List ℤ → ℚ}
    {tab : List ((List ℤ × List ℤ) × ℤ × ℤ)} {a b : List ℤ} {q : ℤ × ℤ} {r : ℚ}
    (htab : ∀ l r, (sortInt l, sortInt r) ∈ tab.map Prod.fst →
      evG l r = pairOfRat (lookupTab tab l r))
    (hguard : ((canonSplitsOfDeg 3 a b).all fun x ↦
      let k₁ := x.2.1.sum - x.1.1.sum
      let k₂ := x.1.1.sum - x.2.1.sum
      ((pF (k₁ :: x.1.1) x.2.1 == (0, 1)) ||
        (sortInt x.1.2, sortInt (k₁ :: x.2.2)) ∈ tab.map Prod.fst) &&
      ((pF x.1.1 (k₂ :: x.2.1) == (0, 1)) ||
        (sortInt (k₂ :: x.1.2), sortInt x.2.2) ∈ tab.map Prod.fst)) = true)
    (hp : evalBracketPair 4 pF (lookupTab tab) a b = q)
    (hr : (q.1 : ℚ) / (q.2 : ℚ) = r) :
    evalBracketQ 4 evF evG a b = r := by
  have hg := List.all_eq_true.mp hguard
  rw [evalBracketQ_eq_pairOfRat (pF := pF) (pG := lookupTab tab)]
  · exact rat_of_pair hp hr
  · intro _ _
    exact ⟨Or.inl (hpF _ _), Or.inl (hpF _ _)⟩
  · intro x hx
    have hxg := hg x hx
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hxg
    refine ⟨?_, ?_⟩
    · rcases hxg.1 with h0 | hm
      · right; exact ⟨by rw [hpF, h0]; simp [pairOfRat], h0⟩
      · left; exact htab _ _ hm
    · rcases hxg.2 with h0 | hm
      · right; exact ⟨by rw [hpF, h0]; simp [pairOfRat], h0⟩
      · left; exact htab _ _ hm

/-- Concrete rational evaluation of `{{H₁, F₁}, F₁} / I` on `m_res8`. -/
@[simp] theorem evalH1F1_F1Q_m_res8 : evalH1F1_F1Q [0, 0, 1, 1] [0, 0, 1, 1] = 1 := by
  rw [evalH1F1_F1Q_def]
  exact evalBracket6_tab_eq evalH1F1Q_tab (by decide)
    (by decide :
      evalBracketPair 6 (lookupTab tabH1F1) pairF1 [0, 0, 1, 1] [0, 0, 1, 1] = (4096, 4096))
    (by norm_num)

/-- Concrete rational evaluation of `{H₁^{res}, F₂} / I` on `m_res8`. -/
@[simp] theorem evalH1ResF2Q_m_res8 : evalH1ResF2Q [0, 0, 1, 1] [0, 0, 1, 1] = 0 := by
  rw [evalH1ResF2Q_def]
  exact evalBracket4_tab_eq evalH1ResQ_eq_pairOfRat evalF2Q_tab (by decide)
    (by decide :
      evalBracketPair 4 pairH1Res (lookupTab tabF2) [0, 0, 1, 1] [0, 0, 1, 1] = (0, 1))
    (by norm_num)

/-- Concrete rational evaluation of `{{{H₀, F₁}, F₁}, F₁} / I` on `m_res8`. -/
@[simp] theorem evalH0F1_F1_F1Q_m_res8 : evalH0F1_F1_F1Q [0, 0, 1, 1] [0, 0, 1, 1] = -3 / 2 := by
  rw [evalH0F1_F1_F1Q_def]
  exact evalBracket6_tab_eq evalH0F1_F1Q_tab (by decide)
    (by decide :
      evalBracketPair 6 (lookupTab tabH0F1_F1) pairF1 [0, 0, 1, 1] [0, 0, 1, 1] =
        (-98304, 65536))
    (by norm_num)

/-- Concrete rational evaluation of `evalC4Q` on `m_res8`. -/
@[simp] theorem evalC4Q_m_res8 : evalC4Q [0, 0, 1, 1] [0, 0, 1, 1] = 1 / 4 := by
  rw [evalC4Q_def, evalH1F1_F1Q_m_res8, evalH1ResF2Q_m_res8, evalH0F1_F1_F1Q_m_res8]
  norm_num

/-- Concrete rational evaluation of `{{H₁, F₁}, F₁} / I` on `m8_l`. -/
@[simp] theorem evalH1F1_F1Q_m8l : evalH1F1_F1Q [1, 1, 1, 1] [0, 0, 0, 4] = 19 / 24 := by
  rw [evalH1F1_F1Q_def]
  exact evalBracket6_tab_eq evalH1F1Q_tab (by decide)
    (by decide :
      evalBracketPair 6 (lookupTab tabH1F1) pairF1 [1, 1, 1, 1] [0, 0, 0, 4] =
        (-14523826176, -18345885696))
    (by norm_num)

/-- Concrete rational evaluation of `{H₁^{res}, F₂} / I` on `m8_l`. -/
@[simp] theorem evalH1ResF2Q_m8l : evalH1ResF2Q [1, 1, 1, 1] [0, 0, 0, 4] = 0 := by
  rw [evalH1ResF2Q_def]
  exact evalBracket4_tab_eq evalH1ResQ_eq_pairOfRat evalF2Q_tab (by decide)
    (by decide :
      evalBracketPair 4 pairH1Res (lookupTab tabF2) [1, 1, 1, 1] [0, 0, 0, 4] = (0, 1))
    (by norm_num)

/-- Concrete rational evaluation of `{{{H₀, F₁}, F₁}, F₁} / I` on `m8_l`. -/
@[simp] theorem evalH0F1_F1_F1Q_m8l : evalH0F1_F1_F1Q [1, 1, 1, 1] [0, 0, 0, 4] = -19 / 24 := by
  rw [evalH0F1_F1_F1Q_def]
  exact evalBracket6_tab_eq evalH0F1_F1Q_tab (by decide)
    (by decide :
      evalBracketPair 6 (lookupTab tabH0F1_F1) pairF1 [1, 1, 1, 1] [0, 0, 0, 4] =
        (14523826176, -18345885696))
    (by norm_num)

/-- Concrete rational evaluation of `{{H₀, F₁}, F₂} / I` on `m8_l`. -/
@[simp] theorem evalH0F1_F2Q_m8l : evalH0F1_F2Q [1, 1, 1, 1] [0, 0, 0, 4] = -5 / 48 := by
  rw [evalH0F1_F2Q_def]
  exact evalBracket4_tab_eq evalH0F1Q_eq_pairOfRat evalF2Q_tab (by decide)
    (by decide :
      evalBracketPair 4 pairH0F1 (lookupTab tabF2) [1, 1, 1, 1] [0, 0, 0, 4] =
        (-1132462080, 10871635968))
    (by norm_num)

/-- Concrete rational evaluation of `{H₁^{res}, F₂^{half}} / I` on `m8_l`. -/
@[simp] theorem evalH1ResF2HalfQ_m8l : evalH1ResF2HalfQ [1, 1, 1, 1] [0, 0, 0, 4] = 0 := by
  rw [evalH1ResF2HalfQ_def]
  exact evalBracket4_tab_eq evalH1ResQ_eq_pairOfRat evalF2HalfQ_tab (by decide)
    (by decide :
      evalBracketPair 4 pairH1Res (lookupTab tabF2Half) [1, 1, 1, 1] [0, 0, 0, 4] = (0, 1))
    (by norm_num)

/-- Concrete rational evaluation of `{{H₀, F₁}, F₂^{half}} / I` on `m8_l`. -/
@[simp] theorem evalH0F1_F2HalfQ_m8l : evalH0F1_F2HalfQ [1, 1, 1, 1] [0, 0, 0, 4] = -5 / 24 := by
  rw [evalH0F1_F2HalfQ_def]
  exact evalBracket4_tab_eq evalH0F1Q_eq_pairOfRat evalF2HalfQ_tab (by decide)
    (by decide :
      evalBracketPair 4 pairH0F1 (lookupTab tabF2Half) [1, 1, 1, 1] [0, 0, 0, 4] =
        (-141557760, 679477248))
    (by norm_num)

/-- Concrete rational evaluation of `evalC4Q` on `m8_l`. -/
@[simp] theorem evalC4Q_m8l : evalC4Q [1, 1, 1, 1] [0, 0, 0, 4] = 19 / 72 := by
  rw [evalC4Q_def, evalH1F1_F1Q_m8l, evalH1ResF2Q_m8l, evalH0F1_F1_F1Q_m8l]
  norm_num

/-- Concrete rational evaluation of `F₃` on `m8_l = u₁⁴ ū₀³ ū₄`. -/
@[simp] theorem evalF3Q_m8l : evalF3Q [1, 1, 1, 1] [0, 0, 0, 4] = -19 / 432 := by
  rw [evalF3Q_def, listPhase1_m8l, evalC4Q_m8l]
  norm_num

end Papers.arxiv_2505_04547

end

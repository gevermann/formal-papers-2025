module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Rooney, "Winning Probabilities of
   Balanced and Nontransitive n-tuples of Dice", arXiv:2505.21950,
   https://arxiv.org/abs/2505.21950. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21950.RationalBounds

/-!
# Integer Side-Count and Central-Word Parameter Bridges

This module formalizes the Section 3 integer parameter constructions of Joshua E. Rooney,
*Winning Probabilities of Balanced and Nontransitive
$n$-tuples of Dice* (`arXiv:2505.21950v1`), converting rational solutions of the $k$ two-sided
probability inequalities into positive side counts $m$, common target pair counts $s = p m^2$, and
nonnegative central-word type parameters $a_1, \dots, a_{n-1} \le m$ satisfying all $n - 2$
adjacent-pair inequalities for $n = 3$, $n = 4$, and $n \ge 5$.

## Main declarations

- `Papers.arxiv_2505_21950.exists_central_params_three`: integer parameter construction for
  $n = 3$ and $p \in (1/2, \pi_3]$.
- `Papers.arxiv_2505_21950.exists_central_params_four`: integer parameter construction for
  $n = 4$ and $p \in (1/2, 2/3]$.
- `Papers.arxiv_2505_21950.exists_central_params_of_five_le`: integer parameter construction for
  $n \ge 5$ and $p \in (1/2, \pi_n)$.

## Source correspondence

- `\label{MainProof}`, `\label{mainLem1Ineqs}`:
  `Papers.arxiv_2505_21950.exists_central_params_three`, `exists_central_params_four`,
  `exists_central_params_of_five_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_21950

private lemma rat_mul_nat_eq_nat_of_den_dvd {r : ℚ} {m : ℕ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hdvd : r.den ∣ m) :
    ∃ u : ℕ, u ≤ m ∧ (u : ℝ) = (r : ℝ) * (m : ℝ) := by
  obtain ⟨c, rfl⟩ := hdvd
  have hnum_nonneg : 0 ≤ r.num := Rat.num_nonneg.mpr hr0
  lift r.num to ℕ using hnum_nonneg with num hnum_eq
  have hnum_le_den : num ≤ r.den := by
    have h1 : r.num ≤ (r.den : ℤ) := by
      have := (Rat.le_iff r 1).mp hr1
      simpa using this
    omega
  refine ⟨num * c, Nat.mul_le_mul_right c hnum_le_den, ?_⟩
  have hden_ne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  rw [Rat.cast_def, ← hnum_eq]
  push_cast
  field_simp

private lemma rat_nonneg_and_le_one_of_real {p : ℚ} (h0 : (0 : ℝ) ≤ (p : ℝ))
    (h1 : (p : ℝ) ≤ 1) : 0 ≤ p ∧ p ≤ 1 :=
  ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

private lemma nat_central_ineq_of_real {m s a b : ℕ} (ha : a ≤ m) (hb : b ≤ m)
    (h : (a : ℝ) * ((m : ℝ) - (b : ℝ)) ≤ (s : ℝ) ∧
      (s : ℝ) ≤ (a : ℝ) * (m : ℝ) + ((m : ℝ) - (a : ℝ)) * ((m : ℝ) - (b : ℝ))) :
    a * (m - b) ≤ s ∧ s ≤ a * m + (m - a) * (m - b) := by
  have hma : ((m - a : ℕ) : ℝ) = (m : ℝ) - (a : ℝ) := Nat.cast_sub ha
  have hmb : ((m - b : ℕ) : ℝ) = (m : ℝ) - (b : ℝ) := Nat.cast_sub hb
  constructor
  · have : ((a * (m - b) : ℕ) : ℝ) ≤ (s : ℝ) := by
      push_cast
      rw [hmb]
      exact h.1
    exact_mod_cast this
  · have : (s : ℝ) ≤ ((a * m + (m - a) * (m - b) : ℕ) : ℝ) := by
      push_cast
      rw [hma, hmb]
      exact h.2
    exact_mod_cast this

private lemma real_central_pair_bounds {m p u v : ℝ}
    (hl : u * (1 - v) ≤ p) (hr : p ≤ u + (1 - u) * (1 - v)) :
    (u * m) * (m - v * m) ≤ p * m ^ 2 ∧
      p * m ^ 2 ≤ (u * m) * m + (m - u * m) * (m - v * m) := by
  have hm_sq : 0 ≤ m ^ 2 := sq_nonneg m
  constructor
  · calc (u * m) * (m - v * m) = (u * (1 - v)) * m ^ 2 := by ring
      _ ≤ p * m ^ 2 := mul_le_mul_of_nonneg_right hl hm_sq
  · calc p * m ^ 2 ≤ (u + (1 - u) * (1 - v)) * m ^ 2 := mul_le_mul_of_nonneg_right hr hm_sq
      _ = (u * m) * m + (m - u * m) * (m - v * m) := by ring

/-- Integer parameter construction for $n = 3$ and any rational $p \in (1/2, \pi_3]$: constructs a
positive integer $m$ and nonnegative integers $a_1, a_2 \le m$ and $s$ satisfying $a_1 + a_2 = m$,
$s = p m^2$, $a_2 m = s$, $(m - a_1) m = s$, and
$a_1 (m - a_2) \le s \le a_1 m + (m - a_1)(m - a_2)$. -/
theorem exists_central_params_three {p : ℚ} (hp_low : (1 / 2 : ℝ) < (p : ℝ))
    (hp_high : (p : ℝ) ≤ rooneyPi 3) :
    ∃ m a₁ a₂ s : ℕ,
      0 < m ∧
      a₁ ≤ m ∧
      a₂ ≤ m ∧
      a₁ + a₂ = m ∧
      (s : ℝ) = (p : ℝ) * (m : ℝ) ^ 2 ∧
      a₂ * m = s ∧
      (m - a₁) * m = s ∧
      (a₁ * (m - a₂) ≤ s ∧ s ≤ a₁ * m + (m - a₁) * (m - a₂)) := by
  have hpi3_lt_one : rooneyPi 3 < 1 := by
    rw [rooneyPi_three]
    have hsqrt5_lt_three : Real.sqrt 5 < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  obtain ⟨hp0, hp1⟩ := rat_nonneg_and_le_one_of_real (by linarith) (by linarith)
  let m : ℕ := 2 * p.den
  have hm_pos : 0 < m := Nat.mul_pos (by norm_num) p.pos
  obtain ⟨a₂, ha₂_le, ha₂_eq⟩ := rat_mul_nat_eq_nat_of_den_dvd hp0 hp1 ⟨2, mul_comm _ _⟩
  let a₁ : ℕ := m - a₂
  let s : ℕ := a₂ * m
  have ha₁_le : a₁ ≤ m := Nat.sub_le m a₂
  have ha₁_add : a₁ + a₂ = m := Nat.sub_add_cancel ha₂_le
  have hm_sub_a₁ : m - a₁ = a₂ := by omega
  have hs_real : (s : ℝ) = (p : ℝ) * (m : ℝ) ^ 2 := by
    dsimp [s]
    push_cast
    rw [ha₂_eq]
    ring
  have hp_quad : (p : ℝ) + (p : ℝ) ^ 2 ≤ 1 := by
    rw [rooneyPi_three] at hp_high
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hphi_quad : ((-1 + Real.sqrt 5) / 2) + ((-1 + Real.sqrt 5) / 2) ^ 2 = 1 := by
      nlinarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hp_sq_le : (p : ℝ) ^ 2 ≤ ((-1 + Real.sqrt 5) / 2) ^ 2 :=
      pow_le_pow_left₀ hp_pos.le hp_high 2
    linarith
  have ha₁_real : (a₁ : ℝ) = (1 - (p : ℝ)) * (m : ℝ) := by
    have : (a₁ : ℝ) + (a₂ : ℝ) = (m : ℝ) := by exact_mod_cast ha₁_add
    linarith [ha₂_eq]
  refine ⟨m, a₁, a₂, s, hm_pos, ha₁_le, ha₂_le, ha₁_add, hs_real, rfl, ?_, ?_⟩
  · rw [hm_sub_a₁]
  · apply nat_central_ineq_of_real ha₁_le ha₂_le
    rw [ha₁_real, ha₂_eq, hs_real]
    apply real_central_pair_bounds
    · have hsub : 1 - (p : ℝ) < 1 / 2 := by linarith
      have hnonneg : 0 ≤ 1 - (p : ℝ) := by linarith
      have hsq : (1 - (p : ℝ)) ^ 2 < (1 / 2) ^ 2 :=
        pow_lt_pow_left₀ hsub hnonneg (by norm_num)
      nlinarith
    · nlinarith

/-- Integer parameter construction for $n = 4$ and any rational $p \in (1/2, 2/3]$: constructs a
positive integer $m$ and nonnegative integers $a_1, a_2, a_3 \le m$ and $s$ satisfying
$s = p m^2$, $a_3 m = s$, $(m - a_1) m = s$, and the two adjacent central-word inequalities. -/
theorem exists_central_params_four {p : ℚ} (hp_low : (1 / 2 : ℝ) < (p : ℝ))
    (hp_high : (p : ℝ) ≤ 2 / 3) :
    ∃ m a₁ a₂ a₃ s : ℕ,
      0 < m ∧
      a₁ ≤ m ∧
      a₂ ≤ m ∧
      a₃ ≤ m ∧
      (s : ℝ) = (p : ℝ) * (m : ℝ) ^ 2 ∧
      a₃ * m = s ∧
      (m - a₁) * m = s ∧
      (a₁ * (m - a₂) ≤ s ∧ s ≤ a₁ * m + (m - a₁) * (m - a₂)) ∧
      (a₂ * (m - a₃) ≤ s ∧ s ≤ a₂ * m + (m - a₂) * (m - a₃)) := by
  obtain ⟨hp0, hp1⟩ := rat_nonneg_and_le_one_of_real (by linarith) (by linarith)
  let m : ℕ := 2 * p.den
  have hm_pos : 0 < m := Nat.mul_pos (by norm_num) p.pos
  obtain ⟨a₃, ha₃_le, ha₃_eq⟩ := rat_mul_nat_eq_nat_of_den_dvd hp0 hp1 ⟨2, mul_comm _ _⟩
  let a₁ : ℕ := m - a₃
  let a₂ : ℕ := p.den
  let s : ℕ := a₃ * m
  have ha₁_le : a₁ ≤ m := Nat.sub_le m a₃
  have ha₂_le : a₂ ≤ m := by dsimp [a₂, m]; omega
  have hm_sub_a₁ : m - a₁ = a₃ := by dsimp [a₁]; omega
  have ha₁_real : (a₁ : ℝ) = (1 - (p : ℝ)) * (m : ℝ) := by
    have hadd : a₁ + a₃ = m := Nat.sub_add_cancel ha₃_le
    have : (a₁ : ℝ) + (a₃ : ℝ) = (m : ℝ) := by exact_mod_cast hadd
    linarith [ha₃_eq]
  have ha₂_real : (a₂ : ℝ) = (1 / 2 : ℝ) * (m : ℝ) := by
    dsimp [a₂, m]
    push_cast
    ring
  have hs_real : (s : ℝ) = (p : ℝ) * (m : ℝ) ^ 2 := by
    dsimp [s]
    push_cast
    rw [ha₃_eq]
    ring
  refine ⟨m, a₁, a₂, a₃, s, hm_pos, ha₁_le, ha₂_le, ha₃_le, hs_real, rfl, ?_, ?_, ?_⟩
  · rw [hm_sub_a₁]
  · apply nat_central_ineq_of_real ha₁_le ha₂_le
    rw [ha₁_real, ha₂_real, hs_real]
    exact real_central_pair_bounds (by linarith) (by linarith)
  · apply nat_central_ineq_of_real ha₂_le ha₃_le
    rw [ha₂_real, ha₃_eq, hs_real]
    exact real_central_pair_bounds (by linarith) (by linarith)

/-- Integer parameter construction for $n \ge 5$ and any rational $p \in (1/2, \pi_n)$: constructs
a positive integer $m$, a common target count $s = p m^2$, and central-word parameters
$a_1, \dots, a_{n-1} \le m$ satisfying $a_{n-1} m = s$, $(m - a_1) m = s$, and all $n - 2$
two-sided adjacent-pair inequalities. -/
theorem exists_central_params_of_five_le {n : ℕ} (hn : 5 ≤ n) {p : ℚ}
    (hp_low : (1 / 2 : ℝ) < (p : ℝ)) (hp_high : (p : ℝ) < rooneyPi n) :
    ∃ (m s : ℕ) (a : ℕ → ℕ),
      0 < m ∧
      (s : ℝ) = (p : ℝ) * (m : ℝ) ^ 2 ∧
      (∀ i ∈ Finset.Icc 1 (n - 1), a i ≤ m) ∧
      a (n - 1) * m = s ∧
      (m - a 1) * m = s ∧
      (∀ i ∈ Finset.Icc 1 (n - 2),
        a i * (m - a (i + 1)) ≤ s ∧ s ≤ a i * m + (m - a i) * (m - a (i + 1))) := by
  classical
  set k := rooneyHalfIndex n
  have hk2 : 2 ≤ k := two_le_rooneyHalfIndex_iff.mpr hn
  obtain ⟨q, hq_Ioo_all, hq_ineqs⟩ := exists_rat_rooneyProbIneqs (by omega) hp_low hp_high
  have hq_Ioo : ∀ j ∈ Finset.Icc 2 k, q j ∈ Set.Ioo (0 : ℚ) 1 := by
    intro j hj
    rw [Finset.mem_Icc, show k = rooneyHalfIndex n from rfl, rooneyHalfIndex_def] at hj
    exact hq_Ioo_all j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [rooneyProbIneqs_def] at hq_ineqs
  obtain ⟨⟨h_first_low, h_first_high⟩, h_mid, ⟨h_last_low, h_last_high⟩⟩ := hq_ineqs
  have hpi_lt_one : rooneyPi n < 1 := by
    rw [rooneyPi_def]
    have hc_pos : 0 < Real.cos (rooneyAngle n) := cos_rooneyAngle_pos (by omega)
    have hpos : 0 < 1 / (4 * Real.cos (rooneyAngle n) ^ 2) := by positivity
    linarith
  obtain ⟨hp0, hp1⟩ := rat_nonneg_and_le_one_of_real (by linarith) (by linarith)
  let D : ℕ := ∏ j ∈ Finset.Icc 2 k, (q j).den
  have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ (q j).pos
  let m : ℕ := 2 * p.den * D
  have hm_pos : 0 < m := Nat.mul_pos (Nat.mul_pos (by norm_num) p.pos) hD_pos
  have hp_dvd : p.den ∣ m := ⟨2 * D, by dsimp [m]; ring⟩
  have hq_dvd : ∀ j ∈ Finset.Icc 2 k, (q j).den ∣ m := by
    intro j hj
    have hdvdD : (q j).den ∣ D := Finset.dvd_prod_of_mem (fun i ↦ (q i).den) hj
    exact dvd_trans hdvdD ⟨2 * p.den, by dsimp [m]; ring⟩
  obtain ⟨u_p, hu_p_le, hu_p_eq⟩ := rat_mul_nat_eq_nat_of_den_dvd hp0 hp1 hp_dvd
  have hq_nat : ∀ j, ∃ u : ℕ, (j ∈ Finset.Icc 2 k → u ≤ m ∧ (u : ℝ) = (q j : ℝ) * (m : ℝ)) := by
    intro j
    by_cases hj : j ∈ Finset.Icc 2 k
    · have hqj := hq_Ioo j hj
      obtain ⟨u, hu_le, hu_eq⟩ :=
        rat_mul_nat_eq_nat_of_den_dvd hqj.1.le hqj.2.le (hq_dvd j hj)
      exact ⟨u, fun _ ↦ ⟨hu_le, hu_eq⟩⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose u_q hu_q_spec using hq_nat
  let half_m : ℕ := p.den * D
  have hhalf_le : half_m ≤ m := by
    change p.den * D ≤ 2 * p.den * D
    nlinarith
  have hhalf_eq : (half_m : ℝ) = (1 / 2 : ℝ) * (m : ℝ) := by
    dsimp [half_m, m]
    push_cast
    ring
  let a : ℕ → ℕ := fun ℓ ↦
    if ℓ = 1 then m - u_p
    else if ℓ ≤ k then m - u_q ℓ
    else if ℓ = k + 1 then (if Even n then half_m else u_q (n - (k + 1)))
    else if ℓ ≤ n - 2 then u_q (n - ℓ)
    else if ℓ = n - 1 then u_p
    else 0
  let s : ℕ := u_p * m
  have hs_real : (s : ℝ) = (p : ℝ) * (m : ℝ) ^ 2 := by
    dsimp [s]
    push_cast
    rw [hu_p_eq]
    ring
  have ha_one : a 1 = m - u_p := by simp [a]
  have ha_last : a (n - 1) = u_p := by
    have h1 : n - 1 ≠ 1 := by omega
    have h2 : ¬ (n - 1 ≤ k) := by
      rw [show k = rooneyHalfIndex n from rfl, rooneyHalfIndex_def]; omega
    have h3 : n - 1 ≠ k + 1 := by
      rw [show k = rooneyHalfIndex n from rfl, rooneyHalfIndex_def]; omega
    have h4 : ¬ (n - 1 ≤ n - 2) := by omega
    simp [a, h1, h2, h3, h4]
  have ha_low : ∀ ℓ ∈ Finset.Icc 2 k, a ℓ = m - u_q ℓ := by
    intro ℓ hℓ
    rw [Finset.mem_Icc] at hℓ
    have h1 : ℓ ≠ 1 := by omega
    simp [a, h1, hℓ.2]
  have ha_mid : a (k + 1) = if Even n then half_m else u_q (n - (k + 1)) := by
    have hk0 : k ≠ 0 := by omega
    have h2 : ¬ (k + 1 ≤ k) := by omega
    simp [a, hk0, h2]
  have ha_high : ∀ ℓ ∈ Finset.Icc (k + 2) (n - 2), a ℓ = u_q (n - ℓ) := by
    intro ℓ hℓ
    rw [Finset.mem_Icc] at hℓ
    have h1 : ℓ ≠ 1 := by omega
    have h2 : ¬ (ℓ ≤ k) := by omega
    have h3 : ℓ ≠ k + 1 := by omega
    simp [a, h1, h2, h3, hℓ.2]
  have hk_rel_all : n = 2 * k + 1 ∨ n = 2 * k + 2 := by
    rw [show k = rooneyHalfIndex n from rfl, rooneyHalfIndex_def]
    omega
  have ha_le : ∀ i ∈ Finset.Icc 1 (n - 1), a i ≤ m := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    by_cases hi1 : i = 1
    · rw [hi1, ha_one]; exact Nat.sub_le _ _
    · by_cases hik : i ≤ k
      · rw [ha_low i (Finset.mem_Icc.mpr ⟨by omega, hik⟩)]; exact Nat.sub_le _ _
      · by_cases hik1 : i = k + 1
        · rw [hik1, ha_mid]
          split_ifs with heven
          · exact hhalf_le
          · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
            have hidx : n - (k + 1) = k := by
              obtain ⟨r, rfl⟩ := hodd
              omega
            rw [hidx]
            exact (hu_q_spec k (Finset.mem_Icc.mpr ⟨hk2, le_rfl⟩)).1
        · by_cases hin2 : i ≤ n - 2
          · rw [ha_high i (Finset.mem_Icc.mpr ⟨by omega, hin2⟩)]
            have hni_mem : n - i ∈ Finset.Icc 2 k := by
              rw [Finset.mem_Icc]
              omega
            exact (hu_q_spec (n - i) hni_mem).1
          · have hin1 : i = n - 1 := by omega
            rw [hin1, ha_last]
            exact hu_p_le
  have ha_real_one : (a 1 : ℝ) = (1 - (p : ℝ)) * (m : ℝ) := by
    rw [ha_one, Nat.cast_sub hu_p_le, hu_p_eq]
    ring
  have ha_real_last : (a (n - 1) : ℝ) = (p : ℝ) * (m : ℝ) := by
    rw [ha_last, hu_p_eq]
  have ha_real_low : ∀ ℓ ∈ Finset.Icc 2 k, (a ℓ : ℝ) = (1 - (q ℓ : ℝ)) * (m : ℝ) := by
    intro ℓ hℓ
    obtain ⟨hu_le, hu_eq⟩ := hu_q_spec ℓ hℓ
    rw [ha_low ℓ hℓ, Nat.cast_sub hu_le, hu_eq]
    ring
  have ha_real_high : ∀ ℓ ∈ Finset.Icc (k + 2) (n - 2),
      (a ℓ : ℝ) = (q (n - ℓ) : ℝ) * (m : ℝ) := by
    intro ℓ hℓ
    have hni_mem : n - ℓ ∈ Finset.Icc 2 k := by
      rw [Finset.mem_Icc] at hℓ ⊢
      rw [show k = rooneyHalfIndex n from rfl, rooneyHalfIndex_def] at hℓ ⊢
      omega
    rw [ha_high ℓ hℓ, (hu_q_spec (n - ℓ) hni_mem).2]
  refine ⟨m, s, a, hm_pos, hs_real, ha_le, ?_, ?_, ?_⟩
  · rw [ha_last]
  · rw [ha_one, show m - (m - u_p) = u_p by omega]
  · intro i hi
    rw [Finset.mem_Icc] at hi
    have hai_le : a i ≤ m := ha_le i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)
    have hai1_le : a (i + 1) ≤ m := ha_le (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    apply nat_central_ineq_of_real hai_le hai1_le
    rw [hs_real]
    have hq2_mem : 2 ∈ Finset.Icc 2 k := Finset.mem_Icc.mpr ⟨le_rfl, hk2⟩
    have hqk_mem : k ∈ Finset.Icc 2 k := Finset.mem_Icc.mpr ⟨hk2, le_rfl⟩
    have hq2_Ioo := hq_Ioo 2 hq2_mem
    have hq2_pos : (0 : ℝ) < (q 2 : ℝ) := by exact_mod_cast hq2_Ioo.1
    have hq2_lt_one : (q 2 : ℝ) < 1 := by exact_mod_cast hq2_Ioo.2
    have hfirst_alg_low : (1 - (p : ℝ)) * (q 2 : ℝ) ≤ (p : ℝ) := by
      have h1 : (q 2 : ℝ) ≤ (p : ℝ) * (1 + (q 2 : ℝ)) :=
        (div_le_iff₀ (by linarith)).mp h_first_low
      linarith
    have hfirst_alg_high : (p : ℝ) ≤ 1 - (p : ℝ) + (p : ℝ) * (q 2 : ℝ) := by
      have h1 : (p : ℝ) * (2 - (q 2 : ℝ)) ≤ 1 :=
        (le_div_iff₀ (by linarith)).mp h_first_high
      linarith
    by_cases hi1 : i = 1
    · subst hi1
      rw [ha_real_one, ha_real_low 2 hq2_mem]
      exact real_central_pair_bounds (by linarith) (by linarith)
    · by_cases hik_sub : i ≤ k - 1
      · have hi_mem_sub : i ∈ Finset.Icc 2 (k - 1) := Finset.mem_Icc.mpr ⟨by omega, hik_sub⟩
        have hi_mem : i ∈ Finset.Icc 2 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hi1_mem : i + 1 ∈ Finset.Icc 2 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        obtain ⟨hmid_l, hmid_r⟩ := h_mid i hi_mem_sub
        rw [ha_real_low i hi_mem, ha_real_low (i + 1) hi1_mem]
        exact real_central_pair_bounds (by linarith) (by linarith)
      · by_cases hik : i = k
        · subst hik
          rw [ha_real_low k hqk_mem]
          rcases Nat.even_or_odd n with heven | hodd
          · have ha_k1 : (a (k + 1) : ℝ) = (1 / 2 : ℝ) * (m : ℝ) := by
              have hmid_even : a (k + 1) = half_m := by simp [ha_mid, heven]
              rw [hmid_even, hhalf_eq]
            rw [ha_k1]
            rw [rooneyParityExp_of_even heven] at h_last_low h_last_high
            push_cast at h_last_low h_last_high
            exact real_central_pair_bounds (by linarith) (by linarith)
          · have hnot_even : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
            have hidx : n - (k + 1) = k := by
              obtain ⟨r, rfl⟩ := hodd
              have hk_eq : k = r := by
                rw [show k = rooneyHalfIndex (2 * r + 1) from rfl, rooneyHalfIndex_def]
                omega
              omega
            have ha_k1 : (a (k + 1) : ℝ) = (q k : ℝ) * (m : ℝ) := by
              have hmid_odd : a (k + 1) = u_q (n - (k + 1)) := by simp [ha_mid, hnot_even]
              rw [hmid_odd, hidx, (hu_q_spec k hqk_mem).2]
            rw [ha_k1]
            rw [rooneyParityExp_of_odd hodd] at h_last_low h_last_high
            push_cast at h_last_low h_last_high
            exact real_central_pair_bounds (by nlinarith) (by nlinarith)
        · by_cases hin2 : i = n - 2
          · subst hin2
            have ha_n2 : (a (n - 2) : ℝ) = (q 2 : ℝ) * (m : ℝ) := by
              by_cases hn5 : n = 5
              · subst hn5
                have hk5 : k = 2 := rfl
                have hodd5 : Odd 5 := by decide
                have hne5 : ¬ Even 5 := Nat.not_even_iff_odd.mpr hodd5
                have hmid5 : a (k + 1) = u_q (5 - (k + 1)) := by simp [ha_mid, hne5]
                rw [show 5 - 2 = k + 1 by omega, hmid5,
                  show 5 - (k + 1) = 2 by omega, (hu_q_spec 2 hq2_mem).2]
              · have hmem_high : n - 2 ∈ Finset.Icc (k + 2) (n - 2) := by
                  rw [Finset.mem_Icc, show k = rooneyHalfIndex n from rfl, rooneyHalfIndex_def]
                  omega
                rw [ha_real_high (n - 2) hmem_high, show n - (n - 2) = 2 by omega]
            rw [show n - 2 + 1 = n - 1 by omega, ha_n2, ha_real_last]
            exact real_central_pair_bounds (by linarith) (by linarith)
          · by_cases hik1 : i = k + 1
            · subst hik1
              have hk2_mem_high : k + 2 ∈ Finset.Icc (k + 2) (n - 2) :=
                Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
              rw [ha_real_high (k + 2) hk2_mem_high]
              rcases Nat.even_or_odd n with heven | hodd
              · have hidx : n - (k + 2) = k := by
                  obtain ⟨r, rfl⟩ := heven
                  have hk_eq : k = r - 1 := by
                    rw [show k = rooneyHalfIndex (r + r) from rfl, rooneyHalfIndex_def]
                    omega
                  omega
                have ha_k1 : (a (k + 1) : ℝ) = (1 / 2 : ℝ) * (m : ℝ) := by
                  have hmid_even : a (k + 1) = half_m := by simp [ha_mid, heven]
                  rw [hmid_even, hhalf_eq]
                rw [ha_k1, hidx]
                rw [rooneyParityExp_of_even heven] at h_last_low h_last_high
                push_cast at h_last_low h_last_high
                exact real_central_pair_bounds (by linarith) (by linarith)
              · have hnot_even : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
                have hn_eq : n = 2 * k + 1 := by
                  obtain ⟨r, rfl⟩ := hodd
                  have hk_eq : k = r := by
                    rw [show k = rooneyHalfIndex (2 * r + 1) from rfl, rooneyHalfIndex_def]
                    omega
                  omega
                have hidx1 : n - (k + 1) = k := by omega
                have hidx2 : n - (k + 2) = k - 1 := by omega
                have hk_sub_mem : k - 1 ∈ Finset.Icc 2 (k - 1) :=
                  Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
                obtain ⟨hmid_l, hmid_r⟩ := h_mid (k - 1) hk_sub_mem
                have hk_sub_succ : k - 1 + 1 = k := by omega
                rw [hk_sub_succ] at hmid_l hmid_r
                have ha_k1 : (a (k + 1) : ℝ) = (q k : ℝ) * (m : ℝ) := by
                  have hmid_odd : a (k + 1) = u_q (n - (k + 1)) := by simp [ha_mid, hnot_even]
                  rw [hmid_odd, hidx1, (hu_q_spec k hqk_mem).2]
                rw [ha_k1, hidx2]
                exact real_central_pair_bounds (by linarith) (by linarith)
            · have hi_high : i ∈ Finset.Icc (k + 2) (n - 2) :=
                Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              have hi1_high : i + 1 ∈ Finset.Icc (k + 2) (n - 2) :=
                Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              rw [ha_real_high i hi_high, ha_real_high (i + 1) hi1_high]
              have hk_rel : n = 2 * k + 1 ∨ n = 2 * k + 2 := by
                rw [show k = rooneyHalfIndex n from rfl, rooneyHalfIndex_def]
                omega
              have hj_mem : n - (i + 1) ∈ Finset.Icc 2 (k - 1) := by
                rw [Finset.mem_Icc]
                omega
              obtain ⟨hmid_l, hmid_r⟩ := h_mid (n - (i + 1)) hj_mem
              have hni_eq : n - i = n - (i + 1) + 1 := by omega
              rw [hni_eq]
              exact real_central_pair_bounds (by linarith) (by linarith)

end Papers.arxiv_2505_21950
end

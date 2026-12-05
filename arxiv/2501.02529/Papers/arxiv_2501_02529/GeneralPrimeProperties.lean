module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shamik Ghosh, "Prime Multiple Missing Graphs", arXiv:2501.02529,
https://arxiv.org/abs/2501.02529 (published in Intelligent Computing, CompCom 2025, LNNS vol. 1423,
Springer, 2025, DOI: 10.1007/978-3-031-92602-0_11). Original paper copyright (c) 2025 Shamik Ghosh,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2501_02529.GeneralPrimeStructure
public import Papers.arxiv_2501_02529.PrimeThreeProperties

import PaperLib.Combinatorics.SimpleGraph.BipartiteHamiltonian

/-!
# Connectedness, Diameter, and Hamiltonicity of General `G(p, n)`

Formalization of Section 7 (`PMMG_ArXive_new.tex`, lines 953–967) of Shamik Ghosh,
*Prime Multiple Missing Graphs* (`arXiv:2501.02529`): universal connectedness, diameter bound `≤ 3`,
Hamiltonicity (`Even n`, `2 < n`), and Hamiltonian paths (`1 ≤ n`) of `G(p, n)` for every odd
prime `p`.

## Main declarations

* `Papers.arxiv_2501_02529.ediam_primeMultipleMissingGraph_le_three`,
  `Papers.arxiv_2501_02529.connected_primeMultipleMissingGraph`,
  `Papers.arxiv_2501_02529.diam_primeMultipleMissingGraph_le_three`:
  universal connectedness and diameter bound `≤ 3` for `G(p, n)` across all odd primes `p`.
* `Papers.arxiv_2501_02529.isHamiltonian_primeMultipleMissingGraph_of_five_le`,
  `Papers.arxiv_2501_02529.hasHamiltonianPath_primeMultipleMissingGraph_of_five_le`,
  `Papers.arxiv_2501_02529.isHamiltonian_primeMultipleMissingGraph`,
  `Papers.arxiv_2501_02529.hasHamiltonianPath_primeMultipleMissingGraph`:
  Hamiltonicity (`Even n`, `2 < n`) and Hamiltonian paths (`1 ≤ n`) of `G(p, n)` for all odd
  primes `p`.

## Source correspondence

* Section 7 (`PMMG_ArXive_new.tex`, lines 953–967): general connectedness, diameter `≤ 3`,
  Hamiltonicity, and Hamiltonian paths for `G(p, n)`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_02529

open SimpleGraph

section GeneralDiameterAndHamiltonicity

private lemma odd_coprime_two {p : ℕ} (hodd : Odd p) : Nat.Coprime p 2 :=
  Nat.coprime_two_right.mpr hodd

private lemma dvd_div_two_iff_of_even {p x : ℕ} (hodd : Odd p) (hx : Even x) :
    p ∣ x / 2 ↔ p ∣ x := by
  have hx2 : 2 * (x / 2) = x := Nat.mul_div_cancel' hx.two_dvd
  exact ⟨fun h ↦ hx2 ▸ dvd_mul_of_dvd_right h 2,
    fun h ↦ (odd_coprime_two hodd).dvd_of_dvd_mul_left (hx2.symm ▸ h)⟩

private lemma add_mod_p_ne_zero_of_lt {p a b : ℕ} (hmod : (a + b) % p = 0)
    (ha0 : 0 < a) (hap : a < p) (hbp : b < p) (hab : a + b ≠ p) : False := by
  by_cases hlt : a + b < p
  · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
  · rw [show a + b = p + (a + b - p) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)] at hmod; omega

private lemma dvd_dist_iff_mod_eq {p a b : ℕ} (hdvd : p ∣ Nat.dist a b) : a % p = b % p := by
  rcases le_total a b with hle | hle <;>
    [rw [Nat.dist_eq_sub_of_le hle] at hdvd; rw [Nat.dist_eq_sub_of_le_right hle] at hdvd] <;>
    (obtain ⟨d, hd⟩ := hdvd;
      first | rw [show b = a + p * d by omega, Nat.add_mul_mod_self_left]
            | rw [show a = b + p * d by omega, Nat.add_mul_mod_self_left])

private lemma even_dist_of_even {a b : ℕ} (ha : Even a) (hb : Even b) : Even (Nat.dist a b) := by
  rcases le_total a b with hle | hle <;>
    [rw [Nat.dist_eq_sub_of_le hle]; rw [Nat.dist_eq_sub_of_le_right hle]] <;>
    [exact hb.tsub ha; exact ha.tsub hb]

private lemma odd_sum_and_dist_of_mod4 {a b : ℕ} (ha : Even a) (hb : Even b)
    (hm4 : (a + b) % 4 = 2) : Odd ((a + b) / 2) ∧ Odd (Nat.dist a b / 2) := by
  have := Nat.even_iff.mp ha; have := Nat.even_iff.mp hb
  refine ⟨Nat.odd_iff.mpr (by omega), Nat.odd_iff.mpr ?_⟩
  rcases le_total a b with hle | hle <;>
    [rw [Nat.dist_eq_sub_of_le hle]; rw [Nat.dist_eq_sub_of_le_right hle]] <;> omega

private lemma not_isNonTrivialMultiple_of_odd_lt {p y : ℕ} (hy : Odd y)
    (hy_lt : y < 3 * p) : ¬ isNonTrivialMultiple p y := fun ⟨k, hk, heq⟩ ↦ by
  have hk_odd : Odd k := Nat.not_even_iff_odd.mp fun he ↦
    Nat.not_even_iff_odd.mpr hy (heq ▸ he.mul_left p)
  obtain ⟨m, rfl⟩ := hk_odd
  have : 3 * p ≤ p * (2 * m + 1) := by
    rw [Nat.mul_comm p]; exact Nat.mul_le_mul_right p (by omega)
  omega

private lemma edist_le_two_of_common {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huw : G.Adj u w) (hwv : G.Adj w v) : G.edist u v ≤ 2 :=
  (Walk.cons huw (Walk.cons hwv Walk.nil)).edist_le

private lemma edist_le_three_of_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) : G.edist u v ≤ 3 :=
  (G.edist_le h.toWalk).trans (by decide : (1 : ℕ∞) ≤ 3)

private lemma edist_le_three_of_path {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) : G.edist a d ≤ 3 :=
  (Walk.cons hab (Walk.cons hbc (Walk.cons hcd Walk.nil))).edist_le

private lemma adj_of_not_dvd_p {p n : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    {u v : evenVertexSet n} (hm4 : (u.1 + v.1) % 4 = 2)
    (hs : ¬ p ∣ u.1 + v.1) (hd : ¬ p ∣ Nat.dist u.1 v.1) :
    (primeMultipleMissingGraph p n).Adj u v := by
  have hu_e := ((mem_evenVertexSet_iff n u.1).mp u.2).1
  have hv_e := ((mem_evenVertexSet_iff n v.1).mp v.2).1
  rw [primeMultipleMissingGraph_adj_iff_mod4]
  refine ⟨hm4, fun hnm ↦ ?_, fun hnm ↦ ?_⟩ <;>
    rw [isNonTrivialMultiple_iff_dvd_and_lt hp.pos] at hnm
  · exact hs ((dvd_div_two_iff_of_even hodd (hu_e.add hv_e)).mp hnm.1)
  · exact hd ((dvd_div_two_iff_of_even hodd (even_dist_of_even hu_e hv_e)).mp hnm.1)

private lemma not_both_p_rel {p u y₁ y₂ : ℕ} (h1 : p ∣ u + y₁ ∨ p ∣ Nat.dist u y₁)
    (h2 : p ∣ u + y₂ ∨ p ∣ Nat.dist u y₂) (hd : ¬ p ∣ Nat.dist y₁ y₂)
    (hs : ¬ p ∣ y₁ + y₂) : False := by
  have to_int : ∀ a b : ℕ, p ∣ Nat.dist a b → (p : ℤ) ∣ (a : ℤ) - (b : ℤ) := fun a b hab ↦ by
    have hz : (p : ℤ) ∣ (Nat.dist a b : ℤ) := Int.natCast_dvd_natCast.mpr hab
    rcases le_total a b with hle | hle
    · rw [Nat.dist_eq_sub_of_le hle, Int.ofNat_sub hle] at hz
      simpa only [dvd_neg] using neg_sub (b : ℤ) (a : ℤ) ▸ hz.neg_right
    · rwa [Nat.dist_eq_sub_of_le_right hle, Int.ofNat_sub hle] at hz
  have of_int : ∀ a b : ℕ, (p : ℤ) ∣ (a : ℤ) - (b : ℤ) → p ∣ Nat.dist a b := fun a b hab ↦ by
    rcases le_total a b with hle | hle
    · rw [Nat.dist_eq_sub_of_le hle]
      rw [← neg_sub (b : ℤ) (a : ℤ), dvd_neg, ← Int.ofNat_sub hle] at hab
      exact Int.natCast_dvd_natCast.mp hab
    · rwa [Nat.dist_eq_sub_of_le_right hle, ← Int.natCast_dvd_natCast, Int.ofNat_sub hle]
  have h1z : (p : ℤ) ∣ (u : ℤ) + (y₁ : ℤ) ∨ (p : ℤ) ∣ (u : ℤ) - (y₁ : ℤ) :=
    h1.imp (fun h ↦ by exact_mod_cast Int.natCast_dvd_natCast.mpr h) (to_int u y₁)
  have h2z : (p : ℤ) ∣ (u : ℤ) + (y₂ : ℤ) ∨ (p : ℤ) ∣ (u : ℤ) - (y₂ : ℤ) :=
    h2.imp (fun h ↦ by exact_mod_cast Int.natCast_dvd_natCast.mpr h) (to_int u y₂)
  rcases h1z with ha | ha <;> rcases h2z with hb | hb
  · exact hd (of_int y₁ y₂ (by simpa [sub_sub_sub_cancel_left] using Int.dvd_sub ha hb))
  · have hsub := Int.dvd_sub ha hb
    rw [show (u : ℤ) + y₁ - (u - y₂) = ((y₁ + y₂ : ℕ) : ℤ) by push_cast; omega] at hsub
    exact hs (Int.natCast_dvd_natCast.mp hsub)
  · have hsub := Int.dvd_sub hb ha
    rw [show (u : ℤ) + y₂ - (u - y₁) = ((y₁ + y₂ : ℕ) : ℤ) by push_cast; omega] at hsub
    exact hs (Int.natCast_dvd_natCast.mp hsub)
  · exact hd (of_int y₁ y₂ (by
      have hsub := Int.dvd_sub hb ha
      rwa [show (u : ℤ) - y₂ - (u - y₁) = (y₁ : ℤ) - y₂ by omega] at hsub))

private lemma adj_or_adj_of_rel {p n : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    {x a b : evenVertexSet n} (hxa : (x.1 + a.1) % 4 = 2) (hxb : (x.1 + b.1) % 4 = 2)
    (hd : ¬ p ∣ Nat.dist a.1 b.1) (hs : ¬ p ∣ a.1 + b.1) :
    (primeMultipleMissingGraph p n).Adj x a ∨ (primeMultipleMissingGraph p n).Adj x b := by
  by_contra! hnot
  have hrel : ∀ {w : evenVertexSet n}, (x.1 + w.1) % 4 = 2 →
      ¬ (primeMultipleMissingGraph p n).Adj x w → p ∣ x.1 + w.1 ∨ p ∣ Nat.dist x.1 w.1 := by
    intro w hm4 hnw; by_contra! hboth; exact hnw (adj_of_not_dvd_p hp hodd hm4 hboth.1 hboth.2)
  exact not_both_p_rel (hrel hxa hnot.1) (hrel hxb hnot.2) hd hs

private lemma exists_common_adj_of_three {p n : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    {x₁ x₂ a b c : evenVertexSet n}
    (hx₁a : (x₁.1 + a.1) % 4 = 2) (hx₁b : (x₁.1 + b.1) % 4 = 2) (hx₁c : (x₁.1 + c.1) % 4 = 2)
    (hx₂a : (x₂.1 + a.1) % 4 = 2) (hx₂b : (x₂.1 + b.1) % 4 = 2) (hx₂c : (x₂.1 + c.1) % 4 = 2)
    (hab : ¬ p ∣ Nat.dist a.1 b.1 ∧ ¬ p ∣ a.1 + b.1)
    (hac : ¬ p ∣ Nat.dist a.1 c.1 ∧ ¬ p ∣ a.1 + c.1)
    (hbc : ¬ p ∣ Nat.dist b.1 c.1 ∧ ¬ p ∣ b.1 + c.1) :
    ∃ w : evenVertexSet n,
      (primeMultipleMissingGraph p n).Adj x₁ w ∧ (primeMultipleMissingGraph p n).Adj x₂ w := by
  have := adj_or_adj_of_rel hp hodd hx₁a hx₁b hab.1 hab.2
  have := adj_or_adj_of_rel hp hodd hx₁a hx₁c hac.1 hac.2
  have := adj_or_adj_of_rel hp hodd hx₁b hx₁c hbc.1 hbc.2
  have := adj_or_adj_of_rel hp hodd hx₂a hx₂b hab.1 hab.2
  have := adj_or_adj_of_rel hp hodd hx₂a hx₂c hac.1 hac.2
  have := adj_or_adj_of_rel hp hodd hx₂b hx₂c hbc.1 hbc.2
  by_cases ha : (primeMultipleMissingGraph p n).Adj x₁ a ∧ (primeMultipleMissingGraph p n).Adj x₂ a
  · exact ⟨a, ha⟩
  · by_cases hb : (primeMultipleMissingGraph p n).Adj x₁ b ∧
        (primeMultipleMissingGraph p n).Adj x₂ b
    · exact ⟨b, hb⟩
    · exact ⟨c, by tauto⟩

private lemma ndvd_of_five_le_small {p k : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (hk : k = 4 ∨ k = 8 ∨ k = 12 ∨ k = 16) : ¬ p ∣ k := by
  have hp2 : ¬ p ∣ 2 := fun hd ↦ absurd (Nat.le_of_dvd (by decide) hd) (by omega)
  have hp3 : ¬ p ∣ 3 := fun hd ↦ absurd (Nat.le_of_dvd (by decide) hd) (by omega)
  rcases hk with rfl | rfl | rfl | rfl
  · exact fun hd ↦ hp2 (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hd))
  · exact fun hd ↦ hp2 (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hd))
  · exact fun hd ↦ (hp.dvd_mul.mp (show p ∣ 3 * 2 ^ 2 from hd)).elim hp3
      (fun h4 ↦ hp2 (hp.dvd_of_dvd_pow h4))
  · exact fun hd ↦ hp2 (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 4 from hd))

private lemma ndvd_of_seven_le_small {p k : ℕ} (hp : Nat.Prime p) (hp7 : 7 ≤ p)
    (hk : k = 4 ∨ k = 8 ∨ k = 12 ∨ k = 16 ∨ k = 20) : ¬ p ∣ k := fun ⟨q, hq⟩ ↦ by
  have hle20 : p * q ≤ 20 := by rw [← hq]; rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
  have hq0 : 1 ≤ q := by
    by_contra! h0; rw [show q = 0 by omega, mul_zero] at hq
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
  have hq2 : q ≤ 2 := by by_contra! h3; have := Nat.mul_le_mul hp7 h3; omega
  by_cases hq1 : q = 1
  · rw [hq1, mul_one] at hq; rw [← hq] at hp
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> exact absurd hp (by decide)
  · have : 2 * p = k := by rw [hq, show q = 2 by omega, Nat.mul_comm]
    rcases hk with h | h | h | h | h <;> rw [h] at this <;>
      exact absurd (by omega : p = 7 ∨ p = 8 ∨ p = 10) (by
        rintro (rfl | rfl | rfl) <;>
          [omega; exact absurd hp (by decide); exact absurd hp (by decide)])

private lemma ediam_le_three_of_five_le {p n : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (hp5 : 5 ≤ p) (hn : 3 * p < 2 * n) : (primeMultipleMissingGraph p n).ediam ≤ 3 := by
  let v2 : evenVertexSet n := ⟨2, ⟨by decide, by decide, by omega⟩⟩
  let v4 : evenVertexSet n := ⟨4, ⟨by decide, by decide, by omega⟩⟩
  let v6 : evenVertexSet n := ⟨6, ⟨by decide, by decide, by omega⟩⟩
  let v8 : evenVertexSet n := ⟨8, ⟨by decide, by decide, by omega⟩⟩
  let v10 : evenVertexSet n := ⟨10, ⟨by decide, by decide, by omega⟩⟩
  have not_nontriv : ∀ y < 2 * p, ¬ isNonTrivialMultiple p y := fun y hy ⟨k, hk, heq⟩ ↦ by
    have : 2 * p ≤ p * k := by rw [Nat.mul_comm p k]; exact Nat.mul_le_mul_right p hk
    omega
  have hadj_pair : ∀ a b : evenVertexSet n, (a.1 = 2 ∨ a.1 = 6) → (b.1 = 4 ∨ b.1 = 8) →
      (primeMultipleMissingGraph p n).Adj a b := fun a b ha hb ↦ by
    rw [primeMultipleMissingGraph_adj_iff_mod4]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;>
      refine ⟨by decide, not_nontriv _ (by omega), not_nontriv _ ?_⟩ <;>
      first | (rw [Nat.dist_eq_sub_of_le (by decide)]; omega)
            | (rw [Nat.dist_eq_sub_of_le_right (by decide)]; omega)
  have h5_rel : ∀ a b : ℕ, Nat.dist a b ∈ ({4, 8, 12, 16} : Set ℕ) →
      a + b ∈ ({4, 8, 12, 16} : Set ℕ) → ¬ p ∣ Nat.dist a b ∧ ¬ p ∣ a + b :=
    fun a b hd hs ↦ ⟨ndvd_of_five_le_small hp hp5 hd, ndvd_of_five_le_small hp hp5 hs⟩
  have h_not_26 : ∀ x ∈ evenPartX n,
      (primeMultipleMissingGraph p n).Adj x v2 ∨ (primeMultipleMissingGraph p n).Adj x v6 :=
    fun x hx ↦ adj_or_adj_of_rel hp hodd (by rw [mem_evenPartX_iff] at hx; dsimp [v2]; omega)
      (by rw [mem_evenPartX_iff] at hx; dsimp [v6]; omega)
      (h5_rel 2 6 (by decide) (by decide)).1 (h5_rel 2 6 (by decide) (by decide)).2
  have h_not_48 : ∀ y ∈ evenPartY n,
      (primeMultipleMissingGraph p n).Adj y v4 ∨ (primeMultipleMissingGraph p n).Adj y v8 :=
    fun y hy ↦ adj_or_adj_of_rel hp hodd (by rw [mem_evenPartY_iff] at hy; dsimp [v4]; omega)
      (by rw [mem_evenPartY_iff] at hy; dsimp [v8]; omega)
      (h5_rel 4 8 (by decide) (by decide)).1 (h5_rel 4 8 (by decide) (by decide)).2
  have h_common_Y : ∀ x₁ ∈ evenPartX n, ∀ x₂ ∈ evenPartX n, ∃ y : evenVertexSet n,
      (primeMultipleMissingGraph p n).Adj x₁ y ∧ (primeMultipleMissingGraph p n).Adj x₂ y := by
    intro x₁ hx₁ x₂ hx₂; rw [mem_evenPartX_iff] at hx₁ hx₂
    exact exists_common_adj_of_three hp hodd (a := v2) (b := v6) (c := v10)
      (by dsimp [v2]; omega) (by dsimp [v6]; omega) (by dsimp [v10]; omega)
      (by dsimp [v2]; omega) (by dsimp [v6]; omega) (by dsimp [v10]; omega)
      (h5_rel 2 6 (by decide) (by decide)) (h5_rel 2 10 (by decide) (by decide))
      (h5_rel 6 10 (by decide) (by decide))
  have h_common_X : ∀ y₁ ∈ evenPartY n, ∀ y₂ ∈ evenPartY n, ∃ x : evenVertexSet n,
      (primeMultipleMissingGraph p n).Adj x y₁ ∧ (primeMultipleMissingGraph p n).Adj x y₂ := by
    intro y₁ hy₁ y₂ hy₂; rw [mem_evenPartY_iff] at hy₁ hy₂
    by_cases hp5_eq : p = 5
    · subst hp5_eq; by_cases hn12 : n ≤ 12
      · have hadj4 : ∀ y : evenVertexSet n, y.1 % 4 = 2 →
            (primeMultipleMissingGraph 5 n).Adj v4 y := fun y hy ↦ by
          have hym := (mem_evenVertexSet_iff n y.1).mp y.2
          obtain ⟨hso, hdo⟩ := odd_sum_and_dist_of_mod4 (a := 4) (by decide) hym.1 (by omega)
          have hd_lt : Nat.dist 4 y.1 / 2 < 3 * 5 := by
            rcases le_total 4 y.1 with hle | hle <;>
              [rw [Nat.dist_eq_sub_of_le hle]; rw [Nat.dist_eq_sub_of_le_right hle]] <;> omega
          exact (primeMultipleMissingGraph_adj_iff_mod4 v4 y).mpr ⟨by dsimp [v4]; omega,
            not_isNonTrivialMultiple_of_odd_lt hso (by dsimp [v4]; omega),
            not_isNonTrivialMultiple_of_odd_lt hdo hd_lt⟩
        exact ⟨v4, hadj4 y₁ hy₁, hadj4 y₂ hy₂⟩
      · let v20 : evenVertexSet n := ⟨20, ⟨by decide, by decide, by omega⟩⟩
        obtain ⟨x, hx1, hx2⟩ := exists_common_adj_of_three Nat.prime_five (by decide)
          (x₁ := y₁) (x₂ := y₂) (a := v4) (b := v8) (c := v20)
          (by dsimp [v4]; omega) (by dsimp [v8]; omega) (by dsimp [v20]; omega)
          (by dsimp [v4]; omega) (by dsimp [v8]; omega) (by dsimp [v20]; omega)
          ⟨by change ¬ 5 ∣ Nat.dist 4 8; decide, by change ¬ 5 ∣ 4 + 8; decide⟩
          ⟨by change ¬ 5 ∣ Nat.dist 4 20; decide, by change ¬ 5 ∣ 4 + 20; decide⟩
          ⟨by change ¬ 5 ∣ Nat.dist 8 20; decide, by change ¬ 5 ∣ 8 + 20; decide⟩
        exact ⟨x, hx1.symm, hx2.symm⟩
    · have hp7 : 7 ≤ p := by obtain ⟨t, rfl⟩ := hodd; omega
      let v12 : evenVertexSet n := ⟨12, ⟨by decide, by decide, by omega⟩⟩
      have h7_rel : ∀ a b : ℕ, Nat.dist a b ∈ ({4, 8, 12, 16, 20} : Set ℕ) →
          a + b ∈ ({4, 8, 12, 16, 20} : Set ℕ) → ¬ p ∣ Nat.dist a b ∧ ¬ p ∣ a + b :=
        fun a b hd hs ↦ ⟨ndvd_of_seven_le_small hp hp7 hd, ndvd_of_seven_le_small hp hp7 hs⟩
      obtain ⟨x, hx1, hx2⟩ := exists_common_adj_of_three hp hodd
        (x₁ := y₁) (x₂ := y₂) (a := v4) (b := v8) (c := v12)
        (by dsimp [v4]; omega) (by dsimp [v8]; omega) (by dsimp [v12]; omega)
        (by dsimp [v4]; omega) (by dsimp [v8]; omega) (by dsimp [v12]; omega)
        (h7_rel 4 8 (by decide) (by decide)) (h7_rel 4 12 (by decide) (by decide))
        (h7_rel 8 12 (by decide) (by decide))
      exact ⟨x, hx1.symm, hx2.symm⟩
  refine ediam_le_of_edist_le fun u v ↦ ?_
  have hmem : ∀ w : evenVertexSet n, w ∈ evenPartX n ∨ w ∈ evenPartY n := fun w ↦
    Set.mem_union _ _ _ |>.mp ((evenPartX_union_evenPartY n).symm ▸ Set.mem_univ w)
  have hxy : ∀ x ∈ evenPartX n, ∀ y ∈ evenPartY n,
      (primeMultipleMissingGraph p n).edist x y ≤ 3 := fun x hx y hy ↦ by
    rcases h_not_26 x hx with hx2 | hx6 <;> rcases h_not_48 y hy with hy4 | hy8
    · exact edist_le_three_of_path hx2 (hadj_pair v2 v4 (.inl rfl) (.inl rfl)) hy4.symm
    · exact edist_le_three_of_path hx2 (hadj_pair v2 v8 (.inl rfl) (.inr rfl)) hy8.symm
    · exact edist_le_three_of_path hx6 (hadj_pair v6 v4 (.inr rfl) (.inl rfl)) hy4.symm
    · exact edist_le_three_of_path hx6 (hadj_pair v6 v8 (.inr rfl) (.inr rfl)) hy8.symm
  rcases hmem u with hu | hu <;> rcases hmem v with hv | hv
  · obtain ⟨y, hy1, hy2⟩ := h_common_Y u hu v hv
    exact (edist_le_two_of_common hy1 hy2.symm).trans (by decide)
  · exact hxy u hu v hv
  · rw [edist_comm]; exact hxy v hv u hu
  · obtain ⟨x, hx1, hx2⟩ := h_common_X u hu v hv
    exact (edist_le_two_of_common hx1.symm hx2).trans (by decide)

private lemma ediam_le_three_of_three {n : ℕ} (hn : 9 < 2 * n) :
    (primeMultipleMissingGraph 3 n).ediam ≤ 3 := by
  have hmem : ∀ w : evenVertexSet n, w ∈ evenPartX n ∨ w ∈ evenPartY n := fun w ↦
    Set.mem_union _ _ _ |>.mp ((evenPartX_union_evenPartY n).symm ▸ Set.mem_univ w)
  by_cases hn_eq : n = 5
  · subst hn_eq
    have hadj4 : ∀ y ∈ evenPartY 5, (primeMultipleMissingGraph 3 5).Adj ⟨4, by decide⟩ y := by
      intro y hy; rw [mem_evenPartY_iff] at hy
      have hym := (mem_evenVertexSet_iff 5 y.1).mp y.2; have := Nat.even_iff.mp hym.1
      rcases (by omega : y.1 = 2 ∨ y.1 = 6 ∨ y.1 = 10) with h | h | h <;>
        exact (primeMultipleMissingGraph_adj_iff_mod4 _ _).mpr (by rw [h]; decide)
    have hadj2 : ∀ x ∈ evenPartX 5, (primeMultipleMissingGraph 3 5).Adj x ⟨2, by decide⟩ := by
      intro x hx; rw [mem_evenPartX_iff] at hx
      have hxm := (mem_evenVertexSet_iff 5 x.1).mp x.2; have := Nat.even_iff.mp hxm.1
      rcases (by omega : x.1 = 4 ∨ x.1 = 8) with h | h <;>
        exact (primeMultipleMissingGraph_adj_iff_mod4 _ _).mpr (by rw [h]; decide)
    have h24 := hadj4 ⟨2, by decide⟩ ((mem_evenPartY_iff 5 _).mpr rfl)
    refine ediam_le_of_edist_le fun u v ↦ ?_
    rcases hmem u with hu | hu <;> rcases hmem v with hv | hv
    · exact (edist_le_two_of_common (hadj2 u hu) (hadj2 v hv).symm).trans (by decide)
    · exact edist_le_three_of_path (hadj2 u hu) h24.symm (hadj4 v hv)
    · rw [edist_comm]; exact edist_le_three_of_path (hadj2 v hv) h24.symm (hadj4 u hu)
    · exact (edist_le_two_of_common (hadj4 u hu).symm (hadj4 v hv)).trans (by decide)
  · let v2 : evenVertexSet n := ⟨2, ⟨by decide, by decide, by omega⟩⟩
    let v4 : evenVertexSet n := ⟨4, ⟨by decide, by decide, by omega⟩⟩
    let v6 : evenVertexSet n := ⟨6, ⟨by decide, by decide, by omega⟩⟩
    let v12 : evenVertexSet n := ⟨12, ⟨by decide, by decide, by omega⟩⟩
    have hv2P : v2 ∈ pmmgSpecialPathSet 3 n 1 := .inr (by dsimp [v2])
    have hv4P : v4 ∈ pmmgSpecialPathSet 3 n 1 := .inl (by dsimp [v4])
    have hv2Y : v2 ∈ evenPartY n := by rw [mem_evenPartY_iff]; dsimp [v2]
    have hv4X : v4 ∈ evenPartX n := by rw [mem_evenPartX_iff]; dsimp [v4]
    have hv6I : v6 ∈ pmmgIndepSet 3 n := by rw [mem_pmmgIndepSet_iff]; dsimp [v6]
    have hv12I : v12 ∈ pmmgIndepSet 3 n := by rw [mem_pmmgIndepSet_iff]; dsimp [v12]
    have hv6Y : v6 ∈ evenPartY n := by rw [mem_evenPartY_iff]; dsimp [v6]
    have hv12X : v12 ∈ evenPartX n := by rw [mem_evenPartX_iff]; dsimp [v12]
    have hsplit : ∀ w : evenVertexSet n,
        w ∈ pmmgIndepSet 3 n ∨ w ∈ pmmgSpecialPathSet 3 n 1 := fun w ↦ by
      rw [mem_pmmgIndepSet_iff, mem_pmmgSpecialPathSet_iff]; omega
    obtain ⟨eP⟩ := induce_pmmgSpecialPathSet_iso_pathGraph Nat.prime_three (by decide)
      n 1 (by decide) (by decide)
    have hP_card : 2 ≤ (pmmgSpecialPathSet 3 n 1).ncard := by
      have hsub : ({v2, v4} : Set (evenVertexSet n)) ⊆ pmmgSpecialPathSet 3 n 1 :=
        Set.insert_subset hv2P (Set.singleton_subset_iff.mpr hv4P)
      have hne : v2 ≠ v4 := fun h ↦ by
        have h1 := congrArg Subtype.val h; dsimp [v2, v4] at h1; omega
      calc 2 = ({v2, v4} : Set (evenVertexSet n)).ncard := (Set.ncard_pair hne).symm
        _ ≤ (pmmgSpecialPathSet 3 n 1).ncard :=
          Set.ncard_le_ncard hsub (pmmgSpecialPathSet 3 n 1).toFinite
    have hP_nbr : ∀ w ∈ pmmgSpecialPathSet 3 n 1, ∃ w' ∈ pmmgSpecialPathSet 3 n 1,
        (primeMultipleMissingGraph 3 n).Adj w w' := fun w hw ↦ by
      let i := eP ⟨w, hw⟩; have := i.isLt
      have ⟨j, hij⟩ : ∃ j, (pathGraph (pmmgSpecialPathSet 3 n 1).ncard).Adj i j :=
        if hi0 : i.val = 0 then ⟨⟨1, by omega⟩, (pathGraph_adj).mpr (.inl (by dsimp; omega))⟩
        else ⟨⟨i.val - 1, by omega⟩, (pathGraph_adj).mpr (.inr (by dsimp; omega))⟩
      refine ⟨(eP.symm j).1, (eP.symm j).2, ?_⟩
      change ((primeMultipleMissingGraph 3 n).induce (pmmgSpecialPathSet 3 n 1)).Adj
        ⟨w, hw⟩ (eP.symm j)
      rw [← eP.map_rel_iff]; simpa [i] using hij
    have hadj_I_P := fun a ha b hb hopp ↦ adj_of_mem_pmmgIndepSet_of_mem_pmmgSpecialPathSet
      Nat.prime_three (by decide) (n := n) (r := 1) (by decide) (by decide)
      (u := a) (v := b) ha hb hopp
    have h24 : (primeMultipleMissingGraph 3 n).Adj v2 v4 := by
      rw [primeMultipleMissingGraph_adj_iff_mod4]; dsimp [v2, v4]
      refine ⟨by decide, fun ⟨k, hk, hpk⟩ ↦ ?_, fun ⟨k, hk, hpk⟩ ↦ ?_⟩
      · have := Nat.mul_le_mul_left 3 hk; omega
      · rw [Nat.dist_eq_sub_of_le (by decide)] at hpk; have := Nat.mul_le_mul_left 3 hk; omega
    have h_I_P : ∀ u ∈ pmmgIndepSet 3 n, ∀ v ∈ pmmgSpecialPathSet 3 n 1,
        (primeMultipleMissingGraph 3 n).edist u v ≤ 3 := fun u huI v hvP ↦ by
      rcases hmem u with huX | huY <;> rcases hmem v with hvX | hvY
      · obtain ⟨v', hv'P, hvv'⟩ := hP_nbr v hvP
        exact (edist_le_two_of_common (hadj_I_P u huI v' hv'P
          (.inl ⟨huX, (isBipartiteWith_primeMultipleMissingGraph 3 n).mem_of_mem_adj hvX hvv'⟩))
          hvv'.symm).trans (by decide)
      · exact edist_le_three_of_adj (hadj_I_P u huI v hvP (.inl ⟨huX, hvY⟩))
      · exact edist_le_three_of_adj (hadj_I_P u huI v hvP (.inr ⟨huY, hvX⟩))
      · obtain ⟨v', hv'P, hvv'⟩ := hP_nbr v hvP
        exact (edist_le_two_of_common (hadj_I_P u huI v' hv'P (.inr ⟨huY,
          (isBipartiteWith_primeMultipleMissingGraph 3 n).mem_of_mem_adj' hvY hvv'.symm⟩))
          hvv'.symm).trans (by decide)
    refine ediam_le_of_edist_le fun u v ↦ ?_
    rcases hsplit u with huI | huP <;> rcases hsplit v with hvI | hvP
    · rcases hmem u with huX | huY <;> rcases hmem v with hvX | hvY
      · exact (edist_le_two_of_common (hadj_I_P u huI v2 hv2P (.inl ⟨huX, hv2Y⟩))
          (hadj_I_P v hvI v2 hv2P (.inl ⟨hvX, hv2Y⟩)).symm).trans (by decide)
      · exact edist_le_three_of_path (hadj_I_P u huI v2 hv2P (.inl ⟨huX, hv2Y⟩)) h24
          (hadj_I_P v hvI v4 hv4P (.inr ⟨hvY, hv4X⟩)).symm
      · exact edist_le_three_of_path (hadj_I_P u huI v4 hv4P (.inr ⟨huY, hv4X⟩)) h24.symm
          (hadj_I_P v hvI v2 hv2P (.inl ⟨hvX, hv2Y⟩)).symm
      · exact (edist_le_two_of_common (hadj_I_P u huI v4 hv4P (.inr ⟨huY, hv4X⟩))
          (hadj_I_P v hvI v4 hv4P (.inr ⟨hvY, hv4X⟩)).symm).trans (by decide)
    · exact h_I_P u huI v hvP
    · rw [edist_comm]; exact h_I_P v hvI u huP
    · rcases hmem u with huX | huY <;> rcases hmem v with hvX | hvY
      · exact (edist_le_two_of_common (hadj_I_P v6 hv6I u huP (.inr ⟨hv6Y, huX⟩)).symm
          (hadj_I_P v6 hv6I v hvP (.inr ⟨hv6Y, hvX⟩))).trans (by decide)
      · obtain ⟨u', hu'P, huu'⟩ := hP_nbr u huP
        exact edist_le_three_of_path huu' (hadj_I_P v12 hv12I u' hu'P (.inl ⟨hv12X,
          (isBipartiteWith_primeMultipleMissingGraph 3 n).mem_of_mem_adj huX huu'⟩)).symm
          (hadj_I_P v12 hv12I v hvP (.inl ⟨hv12X, hvY⟩))
      · rw [edist_comm]; obtain ⟨v', hv'P, hvv'⟩ := hP_nbr v hvP
        exact edist_le_three_of_path hvv' (hadj_I_P v12 hv12I v' hv'P (.inl ⟨hv12X,
          (isBipartiteWith_primeMultipleMissingGraph 3 n).mem_of_mem_adj hvX hvv'⟩)).symm
          (hadj_I_P v12 hv12I u huP (.inl ⟨hv12X, huY⟩))
      · exact (edist_le_two_of_common (hadj_I_P v12 hv12I u huP (.inl ⟨hv12X, huY⟩)).symm
          (hadj_I_P v12 hv12I v hvP (.inl ⟨hv12X, hvY⟩))).trans (by decide)

/-- For every odd prime `p` and every `n : ℕ`, the extended diameter of `G(p, n)` is at most `3`. -/
theorem ediam_primeMultipleMissingGraph_le_three {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (n : ℕ) : (primeMultipleMissingGraph p n).ediam ≤ 3 := by
  by_cases hle : 2 * n ≤ 3 * p
  · rw [primeMultipleMissingGraph_eq_completeBipartiteEvenGraph hodd hle]
    exact (ediam_completeBipartiteEvenGraph_le_two n).trans (by decide)
  · by_cases hp3_eq : p = 3
    · subst hp3_eq; exact ediam_le_three_of_three (by omega)
    · have hp2 := hp.two_le
      exact ediam_le_three_of_five_le hp hodd (by obtain ⟨t, rfl⟩ := hodd; omega) (by omega)

/-- For every odd prime `p` and `1 ≤ n`, the graph `G(p, n)` is connected. -/
theorem connected_primeMultipleMissingGraph {p n : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (hn : 1 ≤ n) : (primeMultipleMissingGraph p n).Connected := by
  have : Nonempty (evenVertexSet n) := ⟨⟨2, ⟨by decide, by decide, by omega⟩⟩⟩
  exact connected_of_ediam_ne_top
    (ne_top_of_le_ne_top (by decide) (ediam_primeMultipleMissingGraph_le_three hp hodd n))

/-- For every odd prime `p` and `n : ℕ`, the diameter of `G(p, n)` is at most `3`. -/
theorem diam_primeMultipleMissingGraph_le_three {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (n : ℕ) : (primeMultipleMissingGraph p n).diam ≤ 3 :=
  ENat.toNat_le_of_le_natCast (ediam_primeMultipleMissingGraph_le_three hp hodd n)

private lemma eq_of_div_eq_of_four_mul_add_mod {p c j₁ j₂ : ℕ} (hp : Nat.Prime p)
    (hp2 : p ≠ 2) (hdiv : j₁ / p = j₂ / p) (hmod : (4 * j₁ + c) % p = (4 * j₂ + c) % p) :
    j₁ = j₂ := by
  wlog hle : j₁ ≤ j₂ generalizing j₁ j₂
  · exact (this hdiv.symm hmod.symm (le_of_not_ge hle)).symm
  conv_rhs at hmod => rw [show 4 * j₂ + c = (4 * j₁ + c) + 4 * (j₂ - j₁) by omega, Nat.add_mod]
  have hlt1 := Nat.mod_lt (4 * j₁ + c) hp.pos; have hlt2 := Nat.mod_lt (4 * (j₂ - j₁)) hp.pos
  have hsub : (4 * (j₂ - j₁)) % p = 0 := by
    by_cases hsum : (4 * j₁ + c) % p + (4 * (j₂ - j₁)) % p < p
    · rw [Nat.mod_eq_of_lt hsum] at hmod; omega
    · have hlt3 : (4 * j₁ + c) % p + (4 * (j₂ - j₁)) % p - p < p := by omega
      have heq2 : (4 * j₁ + c) % p + (4 * (j₂ - j₁)) % p =
          p + ((4 * j₁ + c) % p + (4 * (j₂ - j₁)) % p - p) := by omega
      rw [heq2, Nat.add_mod_left, Nat.mod_eq_of_lt hlt3] at hmod; omega
  have hp4 : Nat.Coprime p 4 := hp.coprime_iff_not_dvd.mpr fun hd ↦
    ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hd))).elim
      (fun h1 ↦ Nat.not_prime_one (h1 ▸ hp)) hp2
  obtain ⟨d, hd⟩ := hp4.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hsub)
  have hlt_p : j₂ - j₁ < p := by
    have h1 := Nat.div_add_mod j₁ p; have h2 := Nat.div_add_mod j₂ p
    have hm1 := Nat.mod_lt j₁ hp.pos; have hm2 := Nat.mod_lt j₂ hp.pos
    rw [hdiv] at h1; omega
  have hd0 : d = 0 := by
    by_contra! hd_pos
    have := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hd_pos); omega
  rw [hd0, mul_zero] at hd; omega

private lemma card_filter_lt_div_le {m p c a : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    ((Finset.univ : Finset (Fin m)).filter fun j ↦
      j.val < (m / p) * p ∧ (4 * j.val + c) % p = a).card ≤ m / p := by
  refine (Finset.card_le_card_of_injOn (t := Finset.range (m / p)) (fun j ↦ j.val / p)
    (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)).trans_eq (Finset.card_range (m / p))
  · rw [Finset.mem_coe, Finset.mem_filter] at hj; rw [Finset.mem_coe, Finset.mem_range]
    exact Nat.div_lt_of_lt_mul (mul_comm p (m / p) ▸ hj.2.1)
  · rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
    exact Fin.ext (eq_of_div_eq_of_four_mul_add_mod hp hp2 h (hj₁.2.2.trans hj₂.2.2.symm))

private lemma card_filter_ge_div_le_one {m p c a : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    ((Finset.univ : Finset (Fin m)).filter fun j ↦
      (m / p) * p ≤ j.val ∧ (4 * j.val + c) % p = a).card ≤ 1 := by
  rw [Finset.card_le_one]; intro j₁ hj₁ j₂ hj₂; rw [Finset.mem_filter] at hj₁ hj₂
  have hdiv_eq : ∀ j : Fin m, (m / p) * p ≤ j.val → j.val / p = m / p := fun j hj ↦ by
    have hm : (m / p) * p + m % p = m := by rw [Nat.mul_comm]; exact Nat.div_add_mod m p
    have hm_lt := Nat.mod_lt m hp.pos
    have h1 : m / p ≤ j.val / p := (Nat.le_div_iff_mul_le hp.pos).mpr hj
    have h2 : j.val / p < m / p + 1 := by
      rw [Nat.div_lt_iff_lt_mul hp.pos, Nat.add_mul, one_mul]; have := j.isLt; omega
    omega
  exact Fin.ext (eq_of_div_eq_of_four_mul_add_mod hp hp2
    ((hdiv_eq j₁ hj₁.2.1).trans (hdiv_eq j₂ hj₂.2.1).symm) (hj₁.2.2.trans hj₂.2.2.symm))

private lemma card_filter_ge_div_le_mod (m p : ℕ) :
    ((Finset.univ : Finset (Fin m)).filter fun j ↦ (m / p) * p ≤ j.val).card ≤ m % p := by
  have hm : (m / p) * p + m % p = m := by rw [Nat.mul_comm]; exact Nat.div_add_mod m p
  refine (Finset.card_le_card_of_injOn (t := Finset.range (m % p)) (fun j ↦ j.val - (m / p) * p)
    (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)).trans_eq (Finset.card_range (m % p))
  · rw [Finset.mem_coe, Finset.mem_filter] at hj; rw [Finset.mem_coe, Finset.mem_range]
    have := j.isLt; dsimp; omega
  · rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂; exact Fin.ext (by dsimp at heq; omega)

private lemma count_nonNbr_le_of_equiv {n m p c : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (hm : p ≤ m) {S : Set (evenVertexSet n)} (e : S ≃ Fin m)
    (he : ∀ w : S, w.1.1 = 4 * (e w).val + c)
    (M : Set (evenVertexSet n)) (hMS : M ⊆ S) {v : evenVertexSet n}
    (hmod_imp : ∀ w ∈ M, w.1 % p = v.1 % p ∨ w.1 % p = (p - v.1 % p) % p)
    (hw0_ex : v.1 % p ≠ 0 → ∃ w₀ ∈ S, w₀ ∉ M ∧
      (w₀.1 % p = v.1 % p ∨ w₀.1 % p = (p - v.1 % p) % p)) :
    2 * M.ncard < m := by
  classical
  have hp2 : p ≠ 2 := by omega
  have hq : 1 ≤ m / p := Nat.div_pos hm hp.pos
  have hdiv_m : (m / p) * p + m % p = m := by rw [mul_comm]; exact Nat.div_add_mod m p
  have hm_ge : 5 * (m / p) + m % p ≤ m := by
    have : 5 * (m / p) ≤ (m / p) * p := by rw [Nat.mul_comm 5]; exact Nat.mul_le_mul_left _ hp5
    omega
  let Mfin : Finset (Fin m) := Finset.univ.filter fun j ↦ (e.symm j).1 ∈ M
  have hM_eq : M.ncard = Mfin.card := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.ofBijective
      (fun x : M ↦ (⟨e ⟨x.1, hMS x.2⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)⟩ : Mfin))
      ⟨fun x y hxy ↦ Subtype.ext (congrArg (fun z : S ↦ z.1)
          (e.injective (congrArg Subtype.val hxy))),
        fun ⟨j, hj⟩ ↦ ⟨⟨(e.symm j).1, (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2⟩,
          Subtype.ext (by simp)⟩⟩)
  let a₁ := v.1 % p; let a₂ := (p - v.1 % p) % p
  let Bad : Finset (Fin m) := Finset.univ.filter fun j ↦
    (4 * j.val + c) % p = a₁ ∨ (4 * j.val + c) % p = a₂
  have hM_sub_Bad : Mfin ⊆ Bad := fun j hj ↦ by
    rw [Finset.mem_filter] at hj ⊢; refine ⟨Finset.mem_univ _, ?_⟩
    have := hmod_imp (e.symm j).1 hj.2; rwa [he (e.symm j), Equiv.apply_symm_apply] at this
  let Bh := fun a ↦ Finset.univ.filter fun j : Fin m ↦
    j.val < (m / p) * p ∧ (4 * j.val + c) % p = a
  let Bt := fun a ↦ Finset.univ.filter fun j : Fin m ↦
    (m / p) * p ≤ j.val ∧ (4 * j.val + c) % p = a
  let BtA := Finset.univ.filter fun j : Fin m ↦ (m / p) * p ≤ j.val
  by_cases hv0 : v.1 % p = 0
  · have hBad_sub : Bad ⊆ Bh 0 ∪ (Bt 0 ∩ BtA) := fun j hj ↦ by
      rw [Finset.mem_filter] at hj
      have h0 : (4 * j.val + c) % p = 0 := by
        rcases hj.2 with h | h <;> simp only [a₁, a₂, hv0, tsub_zero, Nat.mod_self] at h <;> exact h
      exact if hlt : j.val < (m / p) * p then Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hj.1, hlt, h0⟩)
      else Finset.mem_union_right _ (Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨hj.1, le_of_not_gt hlt, h0⟩,
          Finset.mem_filter.mpr ⟨hj.1, le_of_not_gt hlt⟩⟩)
    have h1h : (Bh 0).card ≤ m / p := card_filter_lt_div_le (a := 0) hp hp2
    have h1t : (Bt 0).card ≤ 1 := card_filter_ge_div_le_one (a := 0) hp hp2
    have hcard_M : M.ncard ≤ m / p + min (m % p) 1 := by
      rw [hM_eq]; exact (Finset.card_le_card (hM_sub_Bad.trans hBad_sub)).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add h1h (le_min
          ((Finset.card_le_card Finset.inter_subset_right).trans (card_filter_ge_div_le_mod m p))
          ((Finset.card_le_card Finset.inter_subset_left).trans h1t))))
    omega
  · obtain ⟨w₀, hw₀S, hw₀M, hw₀_mod⟩ := hw0_ex hv0
    let j₀ : Fin m := e ⟨w₀, hw₀S⟩
    have hj₀_Bad : j₀ ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hej₀ := he ⟨w₀, hw₀S⟩; dsimp [j₀] at hej₀ ⊢; rwa [← hej₀]⟩
    have hj₀_M : j₀ ∉ Mfin := fun hmem ↦ hw₀M (by
      rw [Finset.mem_filter] at hmem; simpa [j₀] using hmem.2)
    have hBad_sub : Bad ⊆ (Bh a₁ ∪ Bh a₂) ∪ ((Bt a₁ ∪ Bt a₂) ∩ BtA) := fun j hj ↦ by
      rw [Finset.mem_filter] at hj
      by_cases hlt : j.val < (m / p) * p
      · apply Finset.mem_union_left; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        exact hj.2.imp (fun h ↦ ⟨hj.1, hlt, h⟩) (fun h ↦ ⟨hj.1, hlt, h⟩)
      · apply Finset.mem_union_right
        rw [Finset.mem_inter, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
          Finset.mem_filter]
        exact ⟨hj.2.imp (fun h ↦ ⟨hj.1, le_of_not_gt hlt, h⟩)
          (fun h ↦ ⟨hj.1, le_of_not_gt hlt, h⟩), hj.1, le_of_not_gt hlt⟩
    have h1h : (Bh a₁).card ≤ m / p := card_filter_lt_div_le (a := a₁) hp hp2
    have h2h : (Bh a₂).card ≤ m / p := card_filter_lt_div_le (a := a₂) hp hp2
    have h1t : (Bt a₁).card ≤ 1 := card_filter_ge_div_le_one (a := a₁) hp hp2
    have h2t : (Bt a₂).card ≤ 1 := card_filter_ge_div_le_one (a := a₂) hp hp2
    have hBad_card : Bad.card ≤ 2 * (m / p) + min (m % p) 2 :=
      (Finset.card_le_card hBad_sub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ((Finset.card_union_le _ _).trans (by omega))
          (le_min ((Finset.card_le_card Finset.inter_subset_right).trans
            (card_filter_ge_div_le_mod m p)) ((Finset.card_le_card Finset.inter_subset_left).trans
              ((Finset.card_union_le _ _).trans (by omega))))))
    have hssub := Finset.card_le_card (Finset.subset_erase.mpr ⟨hM_sub_Bad, hj₀_M⟩)
    rw [Finset.card_erase_of_mem hj₀_Bad, ← hM_eq] at hssub
    have := Finset.card_pos.mpr ⟨j₀, hj₀_Bad⟩; omega

private lemma isHamiltonian_dirac_step_lt {p m : ℕ} (hp5 : 5 ≤ p) (hm2 : 2 ≤ m)
    (hmp : m < p) {v : evenVertexSet (2 * m)} {S : Set (evenVertexSet (2 * m))}
    (hmodS : ∀ w ∈ S, (v.1 + w.1) % 4 = 2) (hS : S.ncard = m)
    (hsub : (primeMultipleMissingGraph p (2 * m)).neighborSet v ⊆ S) :
    m < 2 * ((primeMultipleMissingGraph p (2 * m)).neighborSet v).ncard := by
  have hsum := Set.ncard_sdiff_add_ncard_of_subset hsub S.toFinite
  suffices hlt : 2 * (S \ (primeMultipleMissingGraph p (2 * m)).neighborSet v).ncard < m by omega
  by_cases hm_eq : m = 2
  · have hempty : S \ (primeMultipleMissingGraph p (2 * m)).neighborSet v = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun w ⟨hwS, hwN⟩ ↦ by
        have hv_m := (mem_evenVertexSet_iff (2 * m) v.1).mp v.2
        have hw_m := (mem_evenVertexSet_iff (2 * m) w.1).mp w.2
        obtain ⟨hso, hdo⟩ := odd_sum_and_dist_of_mod4 hv_m.1 hw_m.1 (hmodS w hwS)
        have hd_lt : Nat.dist v.1 w.1 / 2 < 3 * p := by
          rcases le_total v.1 w.1 with h | h <;>
            [rw [Nat.dist_eq_sub_of_le h]; rw [Nat.dist_eq_sub_of_le_right h]] <;> omega
        exact hwN ((mem_neighborSet _ _ _).mpr ((primeMultipleMissingGraph_adj_iff_mod4 v w).mpr
          ⟨hmodS w hwS, not_isNonTrivialMultiple_of_odd_lt hso (by omega),
            not_isNonTrivialMultiple_of_odd_lt hdo hd_lt⟩))
    rw [hempty, Set.ncard_empty]; omega
  · have hss : (S \ (primeMultipleMissingGraph p (2 * m)).neighborSet v).Subsingleton := by
      have heq6 : ∀ w ∈ S \ (primeMultipleMissingGraph p (2 * m)).neighborSet v,
          w.1 = 6 * p - v.1 := fun w hw ↦ by
        have hwN : ¬ (primeMultipleMissingGraph p (2 * m)).Adj v w :=
          fun ha ↦ hw.2 (((primeMultipleMissingGraph p (2 * m)).mem_neighborSet v w).mpr ha)
        have hv_m := (mem_evenVertexSet_iff (2 * m) v.1).mp v.2
        have hw_m := (mem_evenVertexSet_iff (2 * m) w.1).mp w.2
        have hm4 := hmodS w hw.1
        obtain ⟨hso, hdo⟩ := odd_sum_and_dist_of_mod4 hv_m.1 hw_m.1 hm4
        have hd_lt : Nat.dist v.1 w.1 / 2 < 3 * p := by
          rcases le_total v.1 w.1 with h | h <;>
            [rw [Nat.dist_eq_sub_of_le h]; rw [Nat.dist_eq_sub_of_le_right h]] <;> omega
        rw [primeMultipleMissingGraph_adj_iff_mod4] at hwN
        have hnd := not_isNonTrivialMultiple_of_odd_lt hdo hd_lt
        have ⟨k, hk, hk_eq⟩ : isNonTrivialMultiple p ((v.1 + w.1) / 2) := by tauto
        have hk_odd : Odd k := Nat.not_even_iff_odd.mp fun he ↦
          Nat.not_even_iff_odd.mpr hso (hk_eq ▸ he.mul_left p)
        have hk3 : 3 ≤ k := by obtain ⟨t, rfl⟩ := hk_odd; omega
        have hk_lt : k < 4 := by
          by_contra! hk4
          have : 4 * p ≤ p * k := by rw [Nat.mul_comm 4]; exact Nat.mul_le_mul_left p hk4
          omega
        rw [show k = 3 by omega] at hk_eq
        have := Nat.even_iff.mp hv_m.1; have := Nat.even_iff.mp hw_m.1; omega
      exact fun w₁ hw₁ w₂ hw₂ ↦ Subtype.ext ((heq6 w₁ hw₁).trans (heq6 w₂ hw₂).symm)
    have hle1 := (Set.ncard_le_one
      (S \ (primeMultipleMissingGraph p (2 * m)).neighborSet v).toFinite).mpr hss
    omega

/-- For any odd prime `p ≥ 5` and any even `n > 2`, the prime multiple missing graph `G(p, n)`
is Hamiltonian. -/
theorem isHamiltonian_primeMultipleMissingGraph_of_five_le {p n : ℕ} (hp : Nat.Prime p)
    (hp5 : 5 ≤ p) (heven : Even n) (hn : 2 < n) :
    (primeMultipleMissingGraph p n).IsHamiltonian := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨m, rfl⟩ := heven.two_dvd; have hm2 : 2 ≤ m := by omega
  have hcardX : (evenPartX (2 * m)).ncard = m := by rw [ncard_evenPartX]; omega
  have hcardY : (evenPartY (2 * m)).ncard = m := by rw [ncard_evenPartY]; omega
  refine PaperLib.SimpleGraph.isHamiltonian_of_bipartite_dirac_ncard
    (isBipartiteWith_primeMultipleMissingGraph p (2 * m)) (evenPartX_union_evenPartY (2 * m))
    hcardX hcardY hm2 fun v ↦ ?_
  have hB := isBipartiteWith_primeMultipleMissingGraph p (2 * m)
  let G := primeMultipleMissingGraph p (2 * m)
  have hmod_imp : ∀ w : evenVertexSet (2 * m), (v.1 + w.1) % 4 = 2 → ¬ G.Adj v w →
      w.1 % p = v.1 % p ∨ w.1 % p = (p - v.1 % p) % p := fun w hm4 hnot ↦ by
    have hv_e := ((mem_evenVertexSet_iff (2 * m) v.1).mp v.2).1
    have hw_e := ((mem_evenVertexSet_iff (2 * m) w.1).mp w.2).1
    rw [primeMultipleMissingGraph_adj_iff_mod4] at hnot
    have hor : isNonTrivialMultiple p ((v.1 + w.1) / 2) ∨
        isNonTrivialMultiple p (Nat.dist v.1 w.1 / 2) := by tauto
    rcases hor with h1 | h2
    · rw [isNonTrivialMultiple_iff_dvd_and_lt hp.pos] at h1
      have hmod0 := Nat.mod_eq_zero_of_dvd ((dvd_div_two_iff_of_even hodd (hv_e.add hw_e)).mp h1.1)
      rw [Nat.add_mod] at hmod0; right
      have hlt_v := Nat.mod_lt v.1 hp.pos; have hlt_w := Nat.mod_lt w.1 hp.pos
      by_cases hv0 : v.1 % p = 0
      · rw [hv0, zero_add, Nat.mod_eq_of_lt hlt_w] at hmod0; simp [hv0, hmod0]
      · have heq_sum : v.1 % p + w.1 % p = p := by
          by_contra! hne
          exact add_mod_p_ne_zero_of_lt hmod0 (Nat.pos_of_ne_zero hv0) hlt_v hlt_w hne
        rw [Nat.mod_eq_of_lt (by omega : p - v.1 % p < p)]; omega
    · rw [isNonTrivialMultiple_iff_dvd_and_lt hp.pos] at h2
      exact .inl (dvd_dist_iff_mod_eq
        ((dvd_div_two_iff_of_even hodd (even_dist_of_even hv_e hw_e)).mp h2.1)).symm
  have not_nontriv_le_p : ∀ y ≤ p, ¬ isNonTrivialMultiple p y := fun y hy ⟨k, hk, heq⟩ ↦ by
    have : 2 * p ≤ p * k := by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left p hk
    omega
  have hw0_witness : p ≤ m → v.1 % p ≠ 0 → ∃ w₀ : evenVertexSet (2 * m),
      (v.1 + w₀.1) % 4 = 2 ∧ G.Adj v w₀ ∧
      (w₀.1 % p = v.1 % p ∨ w₀.1 % p = (p - v.1 % p) % p) := fun hpm hv0 ↦ by
    have hv_mem := (mem_evenVertexSet_iff (2 * m) v.1).mp v.2
    have hv_e := Nat.even_iff.mp hv_mem.1; obtain ⟨t, ht⟩ := hodd
    by_cases hv_lt : v.1 < 2 * p
    · let w₀ : evenVertexSet (2 * m) :=
        ⟨2 * p - v.1, (mem_evenVertexSet_iff _ _).mpr ⟨Nat.even_iff.mpr (by omega),
          by omega, by omega⟩⟩
      have hd_le : Nat.dist v.1 w₀.1 / 2 ≤ p := by
        dsimp [w₀]; rcases le_total v.1 (2 * p - v.1) with h | h <;>
          [rw [Nat.dist_eq_sub_of_le h]; rw [Nat.dist_eq_sub_of_le_right h]] <;> omega
      refine ⟨w₀, by dsimp [w₀]; omega, (primeMultipleMissingGraph_adj_iff_mod4 v w₀).mpr
        ⟨by dsimp [w₀]; omega, not_nontriv_le_p _ (by dsimp [w₀]; omega),
          not_nontriv_le_p _ hd_le⟩, .inr ?_⟩
      dsimp [w₀]; have hdiv := Nat.div_add_mod v.1 p; have hlt := Nat.mod_lt v.1 hp.pos
      have hd_lt2 : v.1 / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr hv_lt
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : v.1 / p ≤ 1) with h0 | h1
      · rw [h0, mul_zero, zero_add] at hdiv
        rw [show 2 * p - v.1 = p + (p - v.1 % p) by omega, Nat.add_mod_left]
      · rw [h1, mul_one] at hdiv; rw [show 2 * p - v.1 = p - v.1 % p by omega]
    · have hv_gt : 2 * p < v.1 := (eq_or_lt_of_le (le_of_not_gt hv_lt)).resolve_left
        fun heq ↦ hv0 (by rw [← heq]; simp)
      let w₀ : evenVertexSet (2 * m) :=
        ⟨v.1 - 2 * p, (mem_evenVertexSet_iff _ _).mpr ⟨Nat.even_iff.mpr (by omega),
          by omega, by omega⟩⟩
      have hd_eq : Nat.dist v.1 w₀.1 / 2 = p := by
        dsimp [w₀]; rw [Nat.dist_eq_sub_of_le_right (by omega)]; omega
      refine ⟨w₀, by dsimp [w₀]; omega, (primeMultipleMissingGraph_adj_iff_mod4 v w₀).mpr
        ⟨by dsimp [w₀]; omega, ?_, not_nontriv_le_p _ hd_eq.le⟩, .inl ?_⟩
      · rw [show (v.1 + w₀.1) / 2 = v.1 - p by dsimp [w₀]; omega,
          isNonTrivialMultiple_iff_dvd_and_lt hp.pos]
        rintro ⟨⟨k, hk⟩, _⟩
        have hv_eq : v.1 = p * k + p := by omega
        rw [← Nat.mul_succ] at hv_eq; exact hv0 (by rw [hv_eq, Nat.mul_mod_right])
      · dsimp [w₀]; conv_rhs => rw [show v.1 = (v.1 - 2 * p) + p * 2 by omega,
          Nat.add_mul_mod_self_left]
  have hopp_step : ∀ (c : ℕ) {S : Set (evenVertexSet (2 * m))}, (e : S ≃ Fin m) →
      (∀ w : S, w.1.1 = 4 * (e w).val + c) → (∀ w ∈ S, (v.1 + w.1) % 4 = 2) →
      (∀ w : evenVertexSet (2 * m), (v.1 + w.1) % 4 = 2 → w ∈ S) →
      S.ncard = m → G.neighborSet v ⊆ S → m < 2 * (G.neighborSet v).ncard := by
    intro c S e he hm4S hS_of_mod hS hsub
    rcases lt_or_ge m p with hmp | hpm
    · exact isHamiltonian_dirac_step_lt hp5 hm2 hmp hm4S hS hsub
    · have hsum := Set.ncard_sdiff_add_ncard_of_subset hsub S.toFinite
      suffices hlt : 2 * (S \ G.neighborSet v).ncard < m by omega
      refine count_nonNbr_le_of_equiv hp hp5 hpm e he (S \ G.neighborSet v) Set.sdiff_subset
        (fun w hw ↦ hmod_imp w (hm4S w hw.1) fun ha ↦ hw.2 ((G.mem_neighborSet v w).mpr ha))
        fun hv0 ↦ ?_
      obtain ⟨w₀, hm4, hadj, hmod0⟩ := hw0_witness hpm hv0
      exact ⟨w₀, hS_of_mod w₀ hm4, fun hmem ↦ hmem.2 ((G.mem_neighborSet v w₀).mpr hadj), hmod0⟩
  rcases Set.mem_union _ _ _ |>.mp
      ((evenPartX_union_evenPartY (2 * m)).symm ▸ Set.mem_univ v) with hvX | hvY
  · refine hopp_step 2 ((evenPartYEquivFin (2 * m)).trans (finCongr (by omega))) (fun w ↦ ?_)
      (fun w hw ↦ by rw [mem_evenPartX_iff] at hvX; rw [mem_evenPartY_iff] at hw; omega)
      (fun w hm4 ↦ by rw [mem_evenPartX_iff] at hvX; rw [mem_evenPartY_iff]; omega)
      hcardY (fun w hw ↦ hB.mem_of_mem_adj hvX ((G.mem_neighborSet v w).mp hw))
    have := evenPartYEquivFin_apply_val (2 * m) w
    have hw_m := (mem_evenVertexSet_iff (2 * m) w.1.1).mp w.1.2
    have hw_y := (mem_evenPartY_iff (2 * m) w.1).mp w.2; dsimp [finCongr]; omega
  · refine hopp_step 4 ((evenPartXEquivFin (2 * m)).trans (finCongr (by omega))) (fun w ↦ ?_)
      (fun w hw ↦ by rw [mem_evenPartY_iff] at hvY; rw [mem_evenPartX_iff] at hw; omega)
      (fun w hm4 ↦ by rw [mem_evenPartY_iff] at hvY; rw [mem_evenPartX_iff]; omega)
      hcardX (fun w hw ↦ hB.mem_of_mem_adj' hvY ((G.mem_neighborSet v w).mp hw).symm)
    have := evenPartXEquivFin_apply_val (2 * m) w
    have hw_m := (mem_evenVertexSet_iff (2 * m) w.1.1).mp w.1.2
    have hw_x := (mem_evenPartX_iff (2 * m) w.1).mp w.2; dsimp [finCongr]; omega

/-- For any odd prime `p ≥ 5` and any `1 ≤ n`, the prime multiple missing graph `G(p, n)`
admits a Hamiltonian path. -/
theorem hasHamiltonianPath_primeMultipleMissingGraph_of_five_le {p n : ℕ} (hp : Nat.Prime p)
    (hp5 : 5 ≤ p) (hn : 1 ≤ n) : (primeMultipleMissingGraph p n).HasHamiltonianPath := by
  by_cases hn1 : n = 1
  · subst hn1
    have : Subsingleton (evenVertexSet 1) := (evenVertexEquivFin 1).subsingleton
    exact ⟨⟨2, by decide⟩, ⟨2, by decide⟩, .nil, Walk.IsHamiltonian.of_subsingleton⟩
  · by_cases hn2 : n = 2
    · subst hn2
      let v2 : evenVertexSet 2 := ⟨2, by decide⟩; let v4 : evenVertexSet 2 := ⟨4, by decide⟩
      have hadj : (primeMultipleMissingGraph p 2).Adj v2 v4 := by
        rw [primeMultipleMissingGraph_adj_iff_mod4]
        refine ⟨by decide, ?_, ?_⟩ <;> rintro ⟨k, hk, hpk⟩ <;>
          have : 2 * p ≤ p * k := by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left p hk
        · dsimp [v2, v4] at hpk; omega
        · dsimp [v2, v4] at hpk; rw [Nat.dist_eq_sub_of_le (by decide)] at hpk; omega
      have hnd : (Walk.cons hadj Walk.nil).support.Nodup :=
        List.nodup_cons.mpr ⟨by simp [v2, v4], List.nodup_singleton _⟩
      refine ⟨v2, v4, Walk.cons hadj Walk.nil, Walk.isHamiltonian_iff_isPath_and_length_eq.mpr
        ⟨(Walk.isPath_def _).mpr hnd, by rw [card_evenVertexSet]; rfl⟩⟩
    · rcases Nat.even_or_odd n with heven | hodd_n
      · exact (isHamiltonian_primeMultipleMissingGraph_of_five_le hp hp5 heven
          (by omega)).hasHamiltonianPath
      · exact hasHamiltonianPath_of_isHamiltonian_succ
          (G := fun k ↦ primeMultipleMissingGraph p k)
          (fun k ↦ primeMultipleMissingGraphInducedEmb (Nat.le_succ k))
          (fun k v ↦ primeMultipleMissingGraphInducedEmb_apply_val (Nat.le_succ k) v)
          (by omega)
          (isHamiltonian_primeMultipleMissingGraph_of_five_le hp hp5 hodd_n.add_one (by omega))

/-- For any odd prime `p` and any even `n > 2`, the prime multiple missing graph `G(p, n)` is
Hamiltonian. -/
theorem isHamiltonian_primeMultipleMissingGraph {p n : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (heven : Even n) (hn : 2 < n) : (primeMultipleMissingGraph p n).IsHamiltonian := by
  have hp3 : 3 ≤ p := hp.odd_iff.mp hodd
  obtain ⟨t, rfl⟩ := hodd
  rcases eq_or_lt_of_le hp3 with h3 | hp5
  · rw [← h3]; exact isHamiltonian_primeMultipleMissingGraph_three heven hn
  · exact isHamiltonian_primeMultipleMissingGraph_of_five_le hp (by omega) heven hn

/-- For any odd prime `p` and any `1 ≤ n`, the prime multiple missing graph `G(p, n)` admits a
Hamiltonian path. -/
theorem hasHamiltonianPath_primeMultipleMissingGraph {p n : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (hn : 1 ≤ n) : (primeMultipleMissingGraph p n).HasHamiltonianPath := by
  have hp3 : 3 ≤ p := hp.odd_iff.mp hodd
  obtain ⟨t, rfl⟩ := hodd
  rcases eq_or_lt_of_le hp3 with h3 | hp5
  · rw [← h3]; exact hasHamiltonianPath_primeMultipleMissingGraph_three hn
  · exact hasHamiltonianPath_primeMultipleMissingGraph_of_five_le hp (by omega) hn

end GeneralDiameterAndHamiltonicity

end Papers.arxiv_2501_02529

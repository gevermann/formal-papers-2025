module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jonathan Chapman and Akshat Mudgal, "Counting 2 x 2 integer matrices with a given determinant",
   arXiv:2509.20259, https://arxiv.org/abs/2509.20259. Original paper copyright (c) 2026
   Jonathan Chapman and Akshat Mudgal, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2509_20259.Basic

import Papers.arxiv_2509_20259.Auxiliary
import Papers.arxiv_2509_20259.TotientAsymptotics

/-!
# Counting $2 \times 2$ Integer Matrices with Determinant Zero

This module formalizes the singular-matrix ($h = 0$) asymptotic formula from Section 1 of Chapman
and Mudgal (`arXiv:2509.20259`), proving that for all integers $N \ge 1$,
$$T(0, N) = \frac{16}{\zeta(2)} N^2 \log N + O(N^2) = \frac{96}{\pi^2} N^2 \log N + O(N^2).$$

## Main declarations

* `exists_abs_matrixDetCount_zero_sub_le`:
  existence of an absolute constant $C > 0$ such that
  $|T(0, N) - (16 / \zeta(2)) N^2 \log N| \le C N^2$ for all $N \ge 1$.
* `exists_abs_matrixDetCount_zero_sub_pi_sq_le`:
  equivalent $\pi^2$ form $|T(0, N) - (96 / \pi^2) N^2 \log N| \le C N^2$ for all $N \ge 1$.

## Source correspondence

* `Paper_1.tex` (`arXiv:2509.20259`), Section 1:
  - Asymptotic formula `\eqref{singularmatrixcount}` for $T(0, N)$ (`Paper_1.tex`, lines 238--240).
-/

@[expose] public section

namespace Papers.arxiv_2509_20259

/-! ### Partition into Boundary and Nonzero Singular Quadruples -/

/-- Quadruples `((a, b), (c, d)) ∈ [-N, N]^4` with `a * d = b * c` and `a * b * c * d = 0`. -/
private def zeroDetBoundaryCount (N : ℕ) : ℕ :=
  (((Finset.Icc (-N : ℤ) N ×ˢ Finset.Icc (-N : ℤ) N) ×ˢ
    (Finset.Icc (-N : ℤ) N ×ˢ Finset.Icc (-N : ℤ) N)).filter
      (fun q ↦ q.1.1 * q.2.2 = q.1.2 * q.2.1 ∧
        (q.1.1 = 0 ∨ q.1.2 = 0 ∨ q.2.1 = 0 ∨ q.2.2 = 0))).card

/-- Quadruples `((a, b), (c, d)) ∈ [-N, N]^4` with `a * d = b * c` and all entries nonzero. -/
private def zeroDetNonzeroCount (N : ℕ) : ℕ :=
  (((Finset.Icc (-N : ℤ) N ×ˢ Finset.Icc (-N : ℤ) N) ×ˢ
    (Finset.Icc (-N : ℤ) N ×ˢ Finset.Icc (-N : ℤ) N)).filter
      (fun q ↦ q.1.1 * q.2.2 = q.1.2 * q.2.1 ∧
        q.1.1 ≠ 0 ∧ q.1.2 ≠ 0 ∧ q.2.1 ≠ 0 ∧ q.2.2 ≠ 0)).card

/-- Positive quadruples `((a, b), (c, d)) ∈ [1, N]^4` with `a * d = b * c`. -/
private def posDetQuadrupleCount (N : ℕ) : ℕ :=
  (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).filter
    (fun q ↦ q.1.1 * q.2.2 = q.1.2 * q.2.1)).card

/-- Partition identity `(s.filter p).card + (s.filter (¬ p ·)).card = s.card`. -/
private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x ↦ ¬ p x)).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : p x <;> simp [hx]

/-- Exact partition `T(0, N) = zeroDetBoundaryCount N + zeroDetNonzeroCount N`. -/
private lemma matrixDetCount_zero_eq_boundary_add_nonzero (N : ℕ) :
    matrixDetCount 0 N = zeroDetBoundaryCount N + zeroDetNonzeroCount N := by
  rw [matrixDetCount_eq_card_quadruple]
  let I := Finset.Icc (-N : ℤ) N
  let S := (I ×ˢ I) ×ˢ (I ×ˢ I)
  have heq :
      S.filter (fun q ↦ q.1.1 * q.2.2 - q.1.2 * q.2.1 = 0) =
        S.filter (fun q ↦ q.1.1 * q.2.2 = q.1.2 * q.2.1) := by
    ext q
    simp only [Finset.mem_filter, sub_eq_zero]
  rw [heq]
  have hpart := card_filter_add_card_filter_not
    (S.filter (fun q ↦ q.1.1 * q.2.2 = q.1.2 * q.2.1))
    (fun q ↦ q.1.1 = 0 ∨ q.1.2 = 0 ∨ q.2.1 = 0 ∨ q.2.2 = 0)
  rw [Finset.filter_filter, Finset.filter_filter] at hpart
  have hnot :
      (S.filter (fun q ↦ q.1.1 * q.2.2 = q.1.2 * q.2.1 ∧
        ¬ (q.1.1 = 0 ∨ q.1.2 = 0 ∨ q.2.1 = 0 ∨ q.2.2 = 0))).card =
      zeroDetNonzeroCount N := by
    dsimp only [zeroDetNonzeroCount, S, I]
    congr 1
    ext q
    simp only [Finset.mem_filter, not_or, ne_eq]
  rw [← hpart, hnot]
  rfl

/-- Upper bound `zeroDetBoundaryCount N ≤ (4 * N + 1) ^ 2`. -/
private lemma zeroDetBoundaryCount_le (N : ℕ) :
    zeroDetBoundaryCount N ≤ (4 * N + 1) ^ 2 := by
  let I := Finset.Icc (-N : ℤ) N
  let B := (I ×ˢ {0}) ∪ ({0} ×ˢ (I.erase 0))
  have hB_card : B.card = 4 * N + 1 := by
    have hdisj : Disjoint (I ×ˢ ({0} : Finset ℤ)) (({0} : Finset ℤ) ×ˢ (I.erase 0)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_erase] at hp1 hp2
      exact hp2.2.1 hp1.2
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
      Finset.card_singleton, one_mul, mul_one, Finset.card_erase_of_mem]
    · have hI : I.card = 2 * N + 1 := by simp only [I, Int.card_Icc]; omega
      omega
    · simp only [I, Finset.mem_Icc]; omega
  rw [sq, ← hB_card, ← Finset.card_product]
  dsimp only [zeroDetBoundaryCount]
  refine Finset.card_le_card_of_injOn (fun q ↦ ((q.1.1, q.2.2), (q.1.2, q.2.1))) ?_ ?_
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq
    rcases hq with ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, hdet, hzero⟩
    have had_zero : q.1.1 = 0 ∨ q.2.2 = 0 := by
      rcases hzero with h0 | h0 | h0 | h0
      · exact Or.inl h0
      · have hmul : q.1.1 * q.2.2 = 0 := by rw [hdet, h0, zero_mul]
        exact mul_eq_zero.mp hmul
      · have hmul : q.1.1 * q.2.2 = 0 := by rw [hdet, h0, mul_zero]
        exact mul_eq_zero.mp hmul
      · exact Or.inr h0
    have hbc_zero : q.1.2 = 0 ∨ q.2.1 = 0 := by
      rcases hzero with h0 | h0 | h0 | h0
      · have hmul : q.1.2 * q.2.1 = 0 := by rw [← hdet, h0, zero_mul]
        exact mul_eq_zero.mp hmul
      · exact Or.inl h0
      · exact Or.inr h0
      · have hmul : q.1.2 * q.2.1 = 0 := by rw [← hdet, h0, mul_zero]
        exact mul_eq_zero.mp hmul
    have hmemB : ∀ x y : ℤ, x ∈ I → y ∈ I → (x = 0 ∨ y = 0) → (x, y) ∈ B := by
      intro x y hx hy hxy
      simp only [B, Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_erase]
      rcases hxy with rfl | rfl
      · by_cases hy0 : y = 0
        · exact Or.inl ⟨hx, hy0⟩
        · exact Or.inr ⟨rfl, hy0, hy⟩
      · exact Or.inl ⟨hx, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_product]
    exact ⟨hmemB q.1.1 q.2.2 ha hd had_zero, hmemB q.1.2 q.2.1 hb hc hbc_zero⟩
  · intro q₁ _ q₂ _ heq
    rcases Prod.mk.inj heq with ⟨had, hbc⟩
    rcases Prod.mk.inj had with ⟨ha, hd⟩
    rcases Prod.mk.inj hbc with ⟨hb, hc⟩
    exact Prod.ext (Prod.ext ha hb) (Prod.ext hc hd)

/-! ### Eight-Fold Sign Symmetry for Nonzero Singular Quadruples -/

/-- Exact sign-symmetry identity `zeroDetNonzeroCount N = 8 * posDetQuadrupleCount N`. -/
private lemma zeroDetNonzeroCount_eq_eight_mul (N : ℕ) :
    zeroDetNonzeroCount N = 8 * posDetQuadrupleCount N := by
  dsimp only [zeroDetNonzeroCount, posDetQuadrupleCount]
  have height : (Finset.univ : Finset (Bool × Bool × Bool)).card = 8 := by decide
  rw [← height, ← Finset.card_product]
  refine Finset.card_bij
    (fun q _ ↦
      ((decide (0 < q.1.1), decide (0 < q.1.2), decide (0 < q.2.1)),
        ((q.1.1.natAbs, q.1.2.natAbs), (q.2.1.natAbs, q.2.2.natAbs)))) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ,
      true_and] at hq ⊢
    rcases hq with ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, hdet, ha0, hb0, hc0, hd0⟩
    have habs_det : q.1.1.natAbs * q.2.2.natAbs = q.1.2.natAbs * q.2.1.natAbs := by
      have h := congrArg Int.natAbs hdet
      simpa only [Int.natAbs_mul] using h
    exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
        ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩, habs_det⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    simp only [Finset.mem_filter] at hq₁ hq₂
    rcases Prod.mk.inj heq with ⟨hsgn, hquad⟩
    rcases Prod.mk.inj hsgn with ⟨hs1, hs23⟩
    rcases Prod.mk.inj hs23 with ⟨hs2, hs3⟩
    rcases Prod.mk.inj hquad with ⟨hab, hcd⟩
    rcases Prod.mk.inj hab with ⟨ha_abs, hb_abs⟩
    rcases Prod.mk.inj hcd with ⟨hc_abs, hd_abs⟩
    have recover : ∀ x y : ℤ, x ≠ 0 → y ≠ 0 → decide (0 < x) = decide (0 < y) →
        x.natAbs = y.natAbs → x = y := by
      intro x y hx0 hy0 hs habs
      by_cases hxp : 0 < x
      · have hyp : 0 < y := of_decide_eq_true (hs.symm.trans (decide_eq_true hxp))
        omega
      · have hyp : ¬ 0 < y := of_decide_eq_false (hs.symm.trans (decide_eq_false hxp))
        omega
    have ha_eq := recover q₁.1.1 q₂.1.1 hq₁.2.2.1 hq₂.2.2.1 hs1 ha_abs
    have hb_eq := recover q₁.1.2 q₂.1.2 hq₁.2.2.2.1 hq₂.2.2.2.1 hs2 hb_abs
    have hc_eq := recover q₁.2.1 q₂.2.1 hq₁.2.2.2.2.1 hq₂.2.2.2.2.1 hs3 hc_abs
    have hmul : q₁.1.1 * q₁.2.2 = q₁.1.1 * q₂.2.2 := by
      calc q₁.1.1 * q₁.2.2 = q₁.1.2 * q₁.2.1 := hq₁.2.1
        _ = q₂.1.2 * q₂.2.1 := by rw [hb_eq, hc_eq]
        _ = q₂.1.1 * q₂.2.2 := hq₂.2.1.symm
        _ = q₁.1.1 * q₂.2.2 := by rw [ha_eq]
    exact Prod.ext (Prod.ext ha_eq hb_eq)
      (Prod.ext hc_eq (mul_left_cancel₀ hq₁.2.2.1 hmul))
  · rintro ⟨⟨pa, pb, pc⟩, ⟨⟨a, b⟩, ⟨c, d⟩⟩⟩ hz
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter,
      Finset.mem_Icc] at hz
    rcases hz with ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, hdet⟩
    let sa : ℤ := if pa then 1 else -1
    let sb : ℤ := if pb then 1 else -1
    let sc : ℤ := if pc then 1 else -1
    let sd : ℤ := sa * sb * sc
    have hsd_sq : sd = 1 ∨ sd = -1 := by
      dsimp only [sd, sa, sb, sc]
      cases pa <;> cases pb <;> cases pc <;> decide
    have hsign_eq : sa * sd = sb * sc := by
      dsimp only [sd, sa, sb, sc]
      cases pa <;> cases pb <;> cases pc <;> decide
    refine ⟨((sa * (a : ℤ), sb * (b : ℤ)), (sc * (c : ℤ), sd * (d : ℤ))), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have hdetZ : (sa * (a : ℤ)) * (sd * (d : ℤ)) = (sb * (b : ℤ)) * (sc * (c : ℤ)) := by
        calc (sa * (a : ℤ)) * (sd * (d : ℤ))
            = (sa * sd) * (((a * d : ℕ) : ℤ)) := by push_cast; ring
          _ = (sb * sc) * (((b * c : ℕ) : ℤ)) := by rw [hsign_eq, hdet]
          _ = (sb * (b : ℤ)) * (sc * (c : ℤ)) := by push_cast; ring
      have hbound : ∀ s : ℤ, ∀ x : ℕ, s = 1 ∨ s = -1 → 1 ≤ x → x ≤ N →
          (-(N : ℤ) ≤ s * (x : ℤ) ∧ s * (x : ℤ) ≤ (N : ℤ)) ∧ s * (x : ℤ) ≠ 0 := by
        intro s x hs hx1 hxN
        rcases hs with rfl | rfl <;> exact ⟨⟨by omega, by omega⟩, by omega⟩
      have hsa : sa = 1 ∨ sa = -1 := by dsimp only [sa]; cases pa <;> simp
      have hsb : sb = 1 ∨ sb = -1 := by dsimp only [sb]; cases pb <;> simp
      have hsc : sc = 1 ∨ sc = -1 := by dsimp only [sc]; cases pc <;> simp
      have hba := hbound sa a hsa ha.1 ha.2
      have hbb := hbound sb b hsb hb.1 hb.2
      have hbc := hbound sc c hsc hc.1 hc.2
      have hbd := hbound sd d hsd_sq hd.1 hd.2
      exact ⟨⟨⟨hba.1, hbb.1⟩, ⟨hbc.1, hbd.1⟩⟩, hdetZ, hba.2, hbb.2, hbc.2, hbd.2⟩
    · simp only [Prod.mk.injEq]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
      · dsimp only [sa]; cases pa
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact decide_eq_false (by omega)
        · simp only [↓reduceIte]; exact decide_eq_true (by omega)
      · dsimp only [sb]; cases pb
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact decide_eq_false (by omega)
        · simp only [↓reduceIte]; exact decide_eq_true (by omega)
      · dsimp only [sc]; cases pc
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact decide_eq_false (by omega)
        · simp only [↓reduceIte]; exact decide_eq_true (by omega)
      · dsimp only [sa]; cases pa <;> simp
      · dsimp only [sb]; cases pb <;> simp
      · dsimp only [sc]; cases pc <;> simp
      · rcases hsd_sq with h1 | h1 <;> simp [h1]

/-! ### GCD Parametrization of Positive Solutions to $a d = b c$ -/

/-- Exact coprime-ratio parametrization of `posDetQuadrupleCount N`. -/
private lemma posDetQuadrupleCount_eq_sum_coprime (N : ℕ) :
    posDetQuadrupleCount N =
      ∑ g ∈ Finset.Icc 1 N,
        ∑ u ∈ Finset.Icc 1 (N / g),
          ∑ v ∈ (Finset.Icc 1 (N / g)).filter (fun v ↦ u.Coprime v),
            min (N / u) (N / v) := by
  dsimp only [posDetQuadrupleCount]
  let T := (Finset.Icc 1 N).sigma fun g ↦
    (Finset.Icc 1 (N / g)).sigma fun u ↦
      ((Finset.Icc 1 (N / g)).filter (fun v ↦ u.Coprime v)).sigma fun v ↦
        Finset.Icc 1 (min (N / u) (N / v))
  have hT_card : T.card =
      ∑ g ∈ Finset.Icc 1 N,
        ∑ u ∈ Finset.Icc 1 (N / g),
          ∑ v ∈ (Finset.Icc 1 (N / g)).filter (fun v ↦ u.Coprime v),
            min (N / u) (N / v) := by
    simp only [T, Finset.card_sigma, Nat.card_Icc, Nat.add_sub_cancel]
  rw [← hT_card]
  refine Finset.card_bij
    (fun q _ ↦
      let g := Nat.gcd q.1.1 q.1.2
      let u := q.1.1 / g
      ⟨g, ⟨u, ⟨q.1.2 / g, q.2.1 / u⟩⟩⟩) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
    rcases hq with ⟨⟨⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩, ⟨⟨hc1, hcN⟩, ⟨hd1, hdN⟩⟩⟩, hdet⟩
    set g := Nat.gcd q.1.1 q.1.2
    set u := q.1.1 / g
    set v := q.1.2 / g
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left q.1.2 ha1
    have hg_dvd_a : g ∣ q.1.1 := Nat.gcd_dvd_left q.1.1 q.1.2
    have hg_dvd_b : g ∣ q.1.2 := Nat.gcd_dvd_right q.1.1 q.1.2
    have hu_pos : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd ha1 hg_dvd_a) hg_pos
    have hv_pos : 1 ≤ v := Nat.div_pos (Nat.le_of_dvd hb1 hg_dvd_b) hg_pos
    have hcop : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg_pos
    have huv_eq : u * q.2.2 = v * q.2.1 := by
      refine Nat.eq_of_mul_eq_mul_left hg_pos ?_
      have hgu : g * u = q.1.1 := Nat.mul_div_cancel' hg_dvd_a
      have hgv : g * v = q.1.2 := Nat.mul_div_cancel' hg_dvd_b
      calc g * (u * q.2.2) = (g * u) * q.2.2 := by ring
        _ = q.1.1 * q.2.2 := by rw [hgu]
        _ = q.1.2 * q.2.1 := hdet
        _ = (g * v) * q.2.1 := by rw [hgv]
        _ = g * (v * q.2.1) := by ring
    have hu_dvd_c : u ∣ q.2.1 := hcop.dvd_of_dvd_mul_left ⟨q.2.2, huv_eq.symm⟩
    have hc_eq : u * (q.2.1 / u) = q.2.1 := Nat.mul_div_cancel' hu_dvd_c
    have hd_eq : v * (q.2.1 / u) = q.2.2 := by
      refine Nat.eq_of_mul_eq_mul_left hu_pos ?_
      calc u * (v * (q.2.1 / u)) = v * (u * (q.2.1 / u)) := by ring
        _ = v * q.2.1 := by rw [hc_eq]
        _ = u * q.2.2 := huv_eq.symm
    have hk_pos : 1 ≤ q.2.1 / u := Nat.div_pos (Nat.le_of_dvd hc1 hu_dvd_c) hu_pos
    have hk_le_u : q.2.1 / u ≤ N / u := Nat.div_le_div_right hcN
    have hk_le_v : q.2.1 / u ≤ N / v := by
      rw [Nat.le_div_iff_mul_le hv_pos, mul_comm, hd_eq]
      exact hdN
    simp only [T, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter]
    exact ⟨⟨hg_pos, le_trans (Nat.le_of_dvd ha1 hg_dvd_a) haN⟩,
      ⟨hu_pos, Nat.div_le_div_right haN⟩,
      ⟨⟨hv_pos, Nat.div_le_div_right hbN⟩, hcop⟩,
      ⟨hk_pos, le_min hk_le_u hk_le_v⟩⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq₁ hq₂
    have hg : Nat.gcd q₁.1.1 q₁.1.2 = Nat.gcd q₂.1.1 q₂.1.2 := congrArg Sigma.fst heq
    have h1 : (⟨q₁.1.1 / Nat.gcd q₁.1.1 q₁.1.2,
          ⟨q₁.1.2 / Nat.gcd q₁.1.1 q₁.1.2, q₁.2.1 / (q₁.1.1 / Nat.gcd q₁.1.1 q₁.1.2)⟩⟩ :
        (u : ℕ) × (v : ℕ) × ℕ) =
        ⟨q₂.1.1 / Nat.gcd q₂.1.1 q₂.1.2,
          ⟨q₂.1.2 / Nat.gcd q₂.1.1 q₂.1.2, q₂.2.1 / (q₂.1.1 / Nat.gcd q₂.1.1 q₂.1.2)⟩⟩ := by
      simpa [hg] using (Sigma.ext_iff.mp heq).2
    have hu : q₁.1.1 / Nat.gcd q₁.1.1 q₁.1.2 = q₂.1.1 / Nat.gcd q₂.1.1 q₂.1.2 :=
      congrArg Sigma.fst h1
    have h2 : (⟨q₁.1.2 / Nat.gcd q₁.1.1 q₁.1.2, q₁.2.1 / (q₁.1.1 / Nat.gcd q₁.1.1 q₁.1.2)⟩ :
          ℕ × ℕ) =
        ⟨q₂.1.2 / Nat.gcd q₂.1.1 q₂.1.2, q₂.2.1 / (q₂.1.1 / Nat.gcd q₂.1.1 q₂.1.2)⟩ := by
      simpa [hu] using (Sigma.ext_iff.mp h1).2
    have hv : q₁.1.2 / Nat.gcd q₁.1.1 q₁.1.2 = q₂.1.2 / Nat.gcd q₂.1.1 q₂.1.2 :=
      congrArg Prod.fst h2
    have hk : q₁.2.1 / (q₁.1.1 / Nat.gcd q₁.1.1 q₁.1.2) =
        q₂.2.1 / (q₂.1.1 / Nat.gcd q₂.1.1 q₂.1.2) := congrArg Prod.snd h2
    have ha_eq : q₁.1.1 = q₂.1.1 := by
      calc q₁.1.1 = Nat.gcd q₁.1.1 q₁.1.2 * (q₁.1.1 / Nat.gcd q₁.1.1 q₁.1.2) :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_left q₁.1.1 q₁.1.2)).symm
        _ = Nat.gcd q₂.1.1 q₂.1.2 * (q₂.1.1 / Nat.gcd q₂.1.1 q₂.1.2) := by rw [hu, hg]
        _ = q₂.1.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left q₂.1.1 q₂.1.2)
    have hb_eq : q₁.1.2 = q₂.1.2 := by
      calc q₁.1.2 = Nat.gcd q₁.1.1 q₁.1.2 * (q₁.1.2 / Nat.gcd q₁.1.1 q₁.1.2) :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_right q₁.1.1 q₁.1.2)).symm
        _ = Nat.gcd q₂.1.1 q₂.1.2 * (q₂.1.2 / Nat.gcd q₂.1.1 q₂.1.2) := by rw [hv, hg]
        _ = q₂.1.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right q₂.1.1 q₂.1.2)
    have hg1_pos : 1 ≤ Nat.gcd q₁.1.1 q₁.1.2 :=
      Nat.gcd_pos_of_pos_left q₁.1.2 hq₁.1.1.1.1
    have hcop1 : (q₁.1.1 / Nat.gcd q₁.1.1 q₁.1.2).Coprime (q₁.1.2 / Nat.gcd q₁.1.1 q₁.1.2) :=
      Nat.coprime_div_gcd_div_gcd hg1_pos
    have hcop2 : (q₂.1.1 / Nat.gcd q₂.1.1 q₂.1.2).Coprime (q₂.1.2 / Nat.gcd q₂.1.1 q₂.1.2) :=
      Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left q₂.1.2 hq₂.1.1.1.1)
    have huv1 : (q₁.1.1 / Nat.gcd q₁.1.1 q₁.1.2) * q₁.2.2 =
        (q₁.1.2 / Nat.gcd q₁.1.1 q₁.1.2) * q₁.2.1 := by
      refine Nat.eq_of_mul_eq_mul_left hg1_pos ?_
      calc Nat.gcd q₁.1.1 q₁.1.2 * ((q₁.1.1 / Nat.gcd q₁.1.1 q₁.1.2) * q₁.2.2)
          = (Nat.gcd q₁.1.1 q₁.1.2 * (q₁.1.1 / Nat.gcd q₁.1.1 q₁.1.2)) * q₁.2.2 := by ring
        _ = q₁.1.1 * q₁.2.2 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
        _ = q₁.1.2 * q₁.2.1 := hq₁.2
        _ = (Nat.gcd q₁.1.1 q₁.1.2 * (q₁.1.2 / Nat.gcd q₁.1.1 q₁.1.2)) * q₁.2.1 := by
            rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
        _ = Nat.gcd q₁.1.1 q₁.1.2 * ((q₁.1.2 / Nat.gcd q₁.1.1 q₁.1.2) * q₁.2.1) := by ring
    have huv2 : (q₂.1.1 / Nat.gcd q₂.1.1 q₂.1.2) * q₂.2.2 =
        (q₂.1.2 / Nat.gcd q₂.1.1 q₂.1.2) * q₂.2.1 := by
      refine Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left q₂.1.2 hq₂.1.1.1.1) ?_
      calc Nat.gcd q₂.1.1 q₂.1.2 * ((q₂.1.1 / Nat.gcd q₂.1.1 q₂.1.2) * q₂.2.2)
          = (Nat.gcd q₂.1.1 q₂.1.2 * (q₂.1.1 / Nat.gcd q₂.1.1 q₂.1.2)) * q₂.2.2 := by ring
        _ = q₂.1.1 * q₂.2.2 := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
        _ = q₂.1.2 * q₂.2.1 := hq₂.2
        _ = (Nat.gcd q₂.1.1 q₂.1.2 * (q₂.1.2 / Nat.gcd q₂.1.1 q₂.1.2)) * q₂.2.1 := by
            rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
        _ = Nat.gcd q₂.1.1 q₂.1.2 * ((q₂.1.2 / Nat.gcd q₂.1.1 q₂.1.2) * q₂.2.1) := by ring
    have hc_eq : q₁.2.1 = q₂.2.1 := by
      calc q₁.2.1 = (q₁.1.1 / Nat.gcd q₁.1.1 q₁.1.2) *
            (q₁.2.1 / (q₁.1.1 / Nat.gcd q₁.1.1 q₁.1.2)) :=
            (Nat.mul_div_cancel' (hcop1.dvd_of_dvd_mul_left ⟨q₁.2.2, huv1.symm⟩)).symm
        _ = (q₂.1.1 / Nat.gcd q₂.1.1 q₂.1.2) *
            (q₂.2.1 / (q₂.1.1 / Nat.gcd q₂.1.1 q₂.1.2)) := by rw [hk, hu]
        _ = q₂.2.1 := Nat.mul_div_cancel' (hcop2.dvd_of_dvd_mul_left ⟨q₂.2.2, huv2.symm⟩)
    have hd_eq : q₁.2.2 = q₂.2.2 := by
      refine Nat.eq_of_mul_eq_mul_left hq₁.1.1.1.1 ?_
      calc q₁.1.1 * q₁.2.2 = q₁.1.2 * q₁.2.1 := hq₁.2
        _ = q₂.1.2 * q₂.2.1 := by rw [hb_eq, hc_eq]
        _ = q₂.1.1 * q₂.2.2 := hq₂.2.symm
        _ = q₁.1.1 * q₂.2.2 := by rw [ha_eq]
    exact Prod.ext (Prod.ext ha_eq hb_eq) (Prod.ext hc_eq hd_eq)
  · rintro ⟨g, u, v, k⟩ hz
    simp only [T, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hz
    rcases hz with ⟨⟨hg1, hgN⟩, ⟨hu1, huN⟩, ⟨⟨hv1, hvN⟩, hcop⟩, ⟨hk1, hkmin⟩⟩
    have hg_pos : 0 < g := by omega
    have hu_pos : 0 < u := by omega
    have hv_pos : 0 < v := by omega
    have hgu : g * u ≤ N := (mul_comm g u) ▸ (Nat.le_div_iff_mul_le hg_pos).mp huN
    have hgv : g * v ≤ N := (mul_comm g v) ▸ (Nat.le_div_iff_mul_le hg_pos).mp hvN
    have huk : u * k ≤ N :=
      (mul_comm u k) ▸ (Nat.le_div_iff_mul_le hu_pos).mp (le_trans hkmin (min_le_left _ _))
    have hvk : v * k ≤ N :=
      (mul_comm v k) ▸ (Nat.le_div_iff_mul_le hv_pos).mp (le_trans hkmin (min_le_right _ _))
    have hgcd : Nat.gcd (g * u) (g * v) = g := by
      rw [Nat.gcd_mul_left, Nat.coprime_iff_gcd_eq_one.mp hcop, mul_one]
    refine ⟨((g * u, g * v), (u * k, v * k)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨⟨Nat.mul_pos hg1 hu1, hgu⟩, ⟨Nat.mul_pos hg1 hv1, hgv⟩⟩,
          ⟨⟨Nat.mul_pos hu1 hk1, huk⟩, ⟨Nat.mul_pos hv1 hk1, hvk⟩⟩⟩, by ring⟩
    · have hu_cancel : (g * u) / g = u := Nat.mul_div_cancel_left u hg_pos
      have hv_cancel : (g * v) / g = v := Nat.mul_div_cancel_left v hg_pos
      have hk_cancel : (u * k) / u = k := Nat.mul_div_cancel_left k hu_pos
      simp only [hgcd, hu_cancel, hv_cancel, hk_cancel]

/-- Exact totient-weighted floor-square formula for `posDetQuadrupleCount N`. -/
private lemma posDetQuadrupleCount_eq_sq_add_two_mul_sum (N : ℕ) :
    posDetQuadrupleCount N =
      N ^ 2 + 2 * ∑ u ∈ Finset.Icc 2 N, u.totient * (N / u) ^ 2 := by
  rw [posDetQuadrupleCount_eq_sum_coprime]
  have hinner : ∀ g ∈ Finset.Icc 1 N,
      (∑ u ∈ Finset.Icc 1 (N / g),
        ∑ v ∈ (Finset.Icc 1 (N / g)).filter (fun v ↦ u.Coprime v),
          min (N / u) (N / v)) =
      N + 2 * ∑ u ∈ Finset.Icc 2 (N / g), u.totient * (N / u) := by
    intro g hg
    rw [Finset.mem_Icc] at hg
    set M := N / g
    have hM1 : 1 ≤ M := Nat.div_pos hg.2 (by omega)
    have hsplit_u : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext u
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1_notmem : (1 : ℕ) ∉ Finset.Icc 2 M := by simp
    rw [hsplit_u, Finset.sum_insert h1_notmem]
    have hdiag :
        (∑ v ∈ (insert 1 (Finset.Icc 2 M)).filter (fun v ↦ (1 : ℕ).Coprime v),
          min (N / 1) (N / v)) =
        N + ∑ v ∈ Finset.Icc 2 M, min N (N / v) := by
      have hf : (insert 1 (Finset.Icc 2 M)).filter (fun v ↦ (1 : ℕ).Coprime v) =
          insert 1 (Finset.Icc 2 M) := by
        ext v
        simp only [Finset.mem_filter, Nat.coprime_one_left_eq_true, and_true]
      rw [hf, Finset.sum_insert h1_notmem, Nat.div_one, min_self]
    have hoff :
        (∑ u ∈ Finset.Icc 2 M,
          ∑ v ∈ (insert 1 (Finset.Icc 2 M)).filter (fun v ↦ u.Coprime v),
            min (N / u) (N / v)) =
        (∑ u ∈ Finset.Icc 2 M, min (N / u) N) +
          ∑ u ∈ Finset.Icc 2 M,
            ∑ v ∈ (Finset.Icc 2 M).filter (fun v ↦ u.Coprime v), min (N / u) (N / v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mem_Icc] at hu
      rw [Finset.filter_insert, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.coprime_one_right u) h),
        Finset.sum_insert]
      · simp only [Nat.div_one]
      · intro hv
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).1
        omega
    let P := ((Finset.Icc 2 M) ×ˢ (Finset.Icc 2 M)).filter (fun p ↦ p.1.Coprime p.2)
    have hP_split :
        (∑ p ∈ P, min (N / p.1) (N / p.2)) =
          2 * ∑ u ∈ Finset.Icc 2 M,
            ∑ v ∈ (Finset.Ico 2 u).filter (fun v ↦ u.Coprime v), (N / u) := by
      let P_gt := P.filter (fun p ↦ p.2 < p.1)
      let P_lt := P.filter (fun p ↦ p.1 < p.2)
      have hP_union : P = P_gt ∪ P_lt := by
        ext p
        simp only [P, P_gt, P_lt, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨hu1, huM⟩, ⟨hv1, hvM⟩⟩, hcop⟩
          rcases lt_trichotomy p.2 p.1 with hlt | heq | hgt
          · exact Or.inl ⟨⟨⟨⟨hu1, huM⟩, ⟨hv1, hvM⟩⟩, hcop⟩, hlt⟩
          · rw [heq, Nat.coprime_self] at hcop
            omega
          · exact Or.inr ⟨⟨⟨⟨hu1, huM⟩, ⟨hv1, hvM⟩⟩, hcop⟩, hgt⟩
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      have hP_disj : Disjoint P_gt P_lt := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 := (Finset.mem_filter.mp hp1).2
        have h2 := (Finset.mem_filter.mp hp2).2
        omega
      have hswap : ∑ p ∈ P_lt, min (N / p.1) (N / p.2) = ∑ p ∈ P_gt, min (N / p.1) (N / p.2) := by
        refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [P_lt, P_gt, P, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩
        · intro p₁ _ p₂ _ h
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          exact Prod.ext h2 h1
        · intro p hp
          simp only [P_gt, P_lt, P, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨(p.2, p.1), ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩, rfl⟩
        · intro p _
          exact min_comm _ _
      have hgt_eval :
          (∑ p ∈ P_gt, min (N / p.1) (N / p.2)) =
            ∑ u ∈ Finset.Icc 2 M,
              ∑ v ∈ (Finset.Ico 2 u).filter (fun v ↦ u.Coprime v), (N / u) := by
        trans (∑ p ∈ (Finset.Icc 2 M).sigma (fun u ↦ (Finset.Ico 2 u).filter (fun v ↦ u.Coprime v)),
          N / p.1)
        · refine Finset.sum_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
          · intro p hp
            simp only [P_gt, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
              Finset.mem_sigma, Finset.mem_Ico] at hp ⊢
            omega
          · intro p₁ _ p₂ _ h
            have h1 : p₁.1 = p₂.1 := congrArg Sigma.fst h
            have h2 : p₁.2 = p₂.2 := by simpa [h1] using (Sigma.ext_iff.mp h).2
            exact Prod.ext h1 h2
          · intro q hq
            simp only [P_gt, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
              Finset.mem_sigma, Finset.mem_Ico] at hq ⊢
            exact ⟨(q.1, q.2), ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hq.2.2⟩,
              by omega⟩, rfl⟩
          · intro p hp
            have hp' := Finset.mem_filter.mp hp
            have hp1 := hp'.1
            simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp1
            exact min_eq_left (Nat.div_le_div_left hp'.2.le (by omega))
        · exact Finset.sum_sigma (s := Finset.Icc 2 M)
            (t := fun u ↦ (Finset.Ico 2 u).filter (fun v ↦ u.Coprime v))
            (f := fun p ↦ N / p.1)
      rw [hP_union, Finset.sum_union hP_disj, hswap, ← two_mul, hgt_eval]
    have hmin_eq :
        (∑ v ∈ Finset.Icc 2 M, min N (N / v)) + (∑ u ∈ Finset.Icc 2 M, min (N / u) N) =
          2 * ∑ u ∈ Finset.Icc 2 M, (N / u) := by
      have h1 : ∀ u ∈ Finset.Icc 2 M, min N (N / u) = N / u :=
        fun u _ ↦ min_eq_right (Nat.div_le_self N u)
      have h2 : ∀ u ∈ Finset.Icc 2 M, min (N / u) N = N / u :=
        fun u _ ↦ min_eq_left (Nat.div_le_self N u)
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← two_mul]
    have hprod_P :
        (∑ u ∈ Finset.Icc 2 M,
          ∑ v ∈ (Finset.Icc 2 M).filter (fun v ↦ u.Coprime v), min (N / u) (N / v)) =
        ∑ p ∈ P, min (N / p.1) (N / p.2) := by
      simp only [P, Finset.sum_filter, Finset.sum_product]
    have htot_eval : ∀ u ∈ Finset.Icc 2 M,
        (N / u) + ∑ v ∈ (Finset.Ico 2 u).filter (fun v ↦ u.Coprime v), (N / u) =
          u.totient * (N / u) := by
      intro u hu
      have hu2 : 2 ≤ u := (Finset.mem_Icc.mp hu).1
      rw [Finset.sum_const, smul_eq_mul]
      have hico_eq : insert 1 ((Finset.Ico 2 u).filter (fun v ↦ u.Coprime v)) =
          (Finset.range u).filter (fun v ↦ u.Coprime v) := by
        ext v
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
        constructor
        · rintro (rfl | ⟨⟨hv2, hvu⟩, hcop⟩)
          · exact ⟨by omega, Nat.coprime_one_right u⟩
          · exact ⟨hvu, hcop⟩
        · rintro ⟨hvu, hcop⟩
          rcases eq_or_ne v 0 with rfl | hv0
          · rw [Nat.coprime_zero_right] at hcop; omega
          · rcases eq_or_ne v 1 with rfl | hv1
            · exact Or.inl rfl
            · exact Or.inr ⟨⟨by omega, hvu⟩, hcop⟩
      have h1_not : (1 : ℕ) ∉ (Finset.Ico 2 u).filter (fun v ↦ u.Coprime v) := by simp
      have hcard_tot : 1 + ((Finset.Ico 2 u).filter (fun v ↦ u.Coprime v)).card = u.totient := by
        rw [add_comm, ← Finset.card_insert_of_notMem h1_not, hico_eq, Nat.totient_eq_card_coprime]
      calc (N / u) + ((Finset.Ico 2 u).filter (fun v ↦ u.Coprime v)).card * (N / u)
          = (1 + ((Finset.Ico 2 u).filter (fun v ↦ u.Coprime v)).card) * (N / u) := by ring
        _ = u.totient * (N / u) := by rw [hcard_tot]
    rw [hdiag, hoff, hprod_P, hP_split]
    have hcomb :
        (N + ∑ v ∈ Finset.Icc 2 M, min N (N / v)) +
          ((∑ u ∈ Finset.Icc 2 M, min (N / u) N) +
            2 * ∑ u ∈ Finset.Icc 2 M,
              ∑ v ∈ (Finset.Ico 2 u).filter (fun v ↦ u.Coprime v), (N / u)) =
        N + 2 * ∑ u ∈ Finset.Icc 2 M,
          ((N / u) + ∑ v ∈ (Finset.Ico 2 u).filter (fun v ↦ u.Coprime v), (N / u)) := by
      have hsum_add :
          (∑ u ∈ Finset.Icc 2 M,
            ((N / u) + ∑ v ∈ (Finset.Ico 2 u).filter (fun v ↦ u.Coprime v), (N / u))) =
          (∑ u ∈ Finset.Icc 2 M, (N / u)) +
            ∑ u ∈ Finset.Icc 2 M,
              ∑ v ∈ (Finset.Ico 2 u).filter (fun v ↦ u.Coprime v), (N / u) :=
        Finset.sum_add_distrib
      rw [hsum_add]
      linarith [hmin_eq]
    rw [hcomb]
    congr 2
    exact Finset.sum_congr rfl htot_eval
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, smul_eq_mul, ← sq, ← Finset.mul_sum]
  congr 2
  let Q := (Finset.Icc 1 N).sigma fun g ↦ Finset.Icc 2 (N / g)
  let R := (Finset.Icc 2 N).sigma fun u ↦ Finset.Icc 1 (N / u)
  have hQ_eq : (∑ g ∈ Finset.Icc 1 N, ∑ u ∈ Finset.Icc 2 (N / g), u.totient * (N / u)) =
      ∑ p ∈ Q, p.2.totient * (N / p.2) :=
    (Finset.sum_sigma (s := Finset.Icc 1 N) (t := fun g ↦ Finset.Icc 2 (N / g))
      (f := fun p ↦ p.2.totient * (N / p.2))).symm
  have hR_eq : (∑ u ∈ Finset.Icc 2 N, u.totient * (N / u) ^ 2) =
      ∑ p ∈ R, p.1.totient * (N / p.1) := by
    trans (∑ u ∈ Finset.Icc 2 N, ∑ _g ∈ Finset.Icc 1 (N / u), u.totient * (N / u))
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, sq]
      ring
    · exact (Finset.sum_sigma (s := Finset.Icc 2 N) (t := fun u ↦ Finset.Icc 1 (N / u))
        (f := fun p ↦ p.1.totient * (N / p.1))).symm
  rw [hQ_eq, hR_eq]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Q, R, Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
    rcases hp with ⟨⟨hg1, hgN⟩, ⟨hu2, hug⟩⟩
    have hug_mul : p.2 * p.1 ≤ N := (Nat.le_div_iff_mul_le (by omega : 0 < p.1)).mp hug
    exact ⟨⟨hu2, le_trans (Nat.le_mul_of_pos_right p.2 (by omega)) hug_mul⟩,
      ⟨hg1, (Nat.le_div_iff_mul_le (by omega : 0 < p.2)).mpr (mul_comm p.1 p.2 ▸ hug_mul)⟩⟩
  · intro p₁ _ p₂ _ h
    have h1 : p₁.2 = p₂.2 := congrArg Sigma.fst h
    have h2 : p₁.1 = p₂.1 := by simpa [h1] using (Sigma.ext_iff.mp h).2
    exact Sigma.ext h2 (heq_of_eq h1)
  · intro q hq
    simp only [R, Finset.mem_sigma, Finset.mem_Icc] at hq
    rcases hq with ⟨⟨hu2, huN⟩, ⟨hg1, hgu⟩⟩
    have hgu_mul : q.2 * q.1 ≤ N := (Nat.le_div_iff_mul_le (by omega : 0 < q.1)).mp hgu
    exact ⟨⟨q.2, q.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr
      ⟨hg1, le_trans (Nat.le_mul_of_pos_right q.2 (by omega)) hgu_mul⟩,
      Finset.mem_Icc.mpr ⟨hu2, (Nat.le_div_iff_mul_le (by omega : 0 < q.2)).mpr
        (mul_comm q.1 q.2 ▸ hgu_mul)⟩⟩, rfl⟩
  · intro _ _; rfl

/-! ### Floor-Square Approximation and Main Asymptotic Theorems -/

/-- Replacing `⌊N / u⌋^2` by `(N / u)^2` in the totient-weighted sum incurs `O(N^2)` error. -/
private lemma abs_sum_totient_floor_sq_sub_le (N : ℕ) :
    |∑ u ∈ Finset.Icc 1 N, (u.totient : ℝ) * (((N / u : ℕ) : ℝ) ^ 2) -
        (N : ℝ) ^ 2 * ∑ u ∈ Finset.Icc 1 N, (u.totient : ℝ) / (u : ℝ) ^ 2| ≤
      2 * (N : ℝ) ^ 2 := by
  have hrhs : (N : ℝ) ^ 2 * ∑ u ∈ Finset.Icc 1 N, (u.totient : ℝ) / (u : ℝ) ^ 2 =
      ∑ u ∈ Finset.Icc 1 N, (u.totient : ℝ) * ((N : ℝ) / (u : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hrhs, ← Finset.sum_sub_distrib, ← abs_neg, ← Finset.sum_neg_distrib,
    abs_of_nonneg]
  · calc ∑ u ∈ Finset.Icc 1 N,
            -((u.totient : ℝ) * (((N / u : ℕ) : ℝ) ^ 2) -
              (u.totient : ℝ) * ((N : ℝ) / (u : ℝ)) ^ 2)
        ≤ ∑ _u ∈ Finset.Icc 1 N, (2 * (N : ℝ)) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
          have hu_pos : (0 : ℝ) < (u : ℝ) := by positivity
          have hq_nonneg : (0 : ℝ) ≤ ((N / u : ℕ) : ℝ) := Nat.cast_nonneg _
          have hq_le : ((N / u : ℕ) : ℝ) ≤ (N : ℝ) / (u : ℝ) := by
            rw [le_div_iff₀ hu_pos]
            exact_mod_cast Nat.div_mul_le_self N u
          have hr_le : (N : ℝ) / (u : ℝ) ≤ ((N / u : ℕ) : ℝ) + 1 := by
            rw [div_le_iff₀ hu_pos]
            have hlt : N < (N / u + 1) * u := by
              linarith [Nat.lt_div_mul_add (a := N) (b := u) hu1, Nat.add_one_mul (N / u) u]
            exact_mod_cast hlt.le
          have hdiff_sq :
              ((N : ℝ) / (u : ℝ)) ^ 2 - ((N / u : ℕ) : ℝ) ^ 2 ≤ 2 * ((N : ℝ) / (u : ℝ)) := by
            have hfac : ((N : ℝ) / (u : ℝ)) ^ 2 - ((N / u : ℕ) : ℝ) ^ 2 =
                ((N : ℝ) / (u : ℝ) - ((N / u : ℕ) : ℝ)) *
                  ((N : ℝ) / (u : ℝ) + ((N / u : ℕ) : ℝ)) := by ring
            rw [hfac]
            nlinarith
          have htot_le : (u.totient : ℝ) / (u : ℝ) ≤ 1 := by
            rw [div_le_one hu_pos]
            exact_mod_cast Nat.totient_le u
          calc -((u.totient : ℝ) * (((N / u : ℕ) : ℝ) ^ 2) -
                (u.totient : ℝ) * ((N : ℝ) / (u : ℝ)) ^ 2)
              = (u.totient : ℝ) * (((N : ℝ) / (u : ℝ)) ^ 2 - ((N / u : ℕ) : ℝ) ^ 2) := by ring
            _ ≤ (u.totient : ℝ) * (2 * ((N : ℝ) / (u : ℝ))) :=
                mul_le_mul_of_nonneg_left hdiff_sq (Nat.cast_nonneg _)
            _ = 2 * (N : ℝ) * ((u.totient : ℝ) / (u : ℝ)) := by ring
            _ ≤ 2 * (N : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left htot_le (by positivity)
            _ = 2 * (N : ℝ) := mul_one _
      _ = 2 * (N : ℝ) ^ 2 := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          ring
  · refine Finset.sum_nonneg fun u hu ↦ ?_
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
    have hu_pos : (0 : ℝ) < (u : ℝ) := by positivity
    have hq_le : ((N / u : ℕ) : ℝ) ≤ (N : ℝ) / (u : ℝ) := by
      rw [le_div_iff₀ hu_pos]
      exact_mod_cast Nat.div_mul_le_self N u
    have hsq_le : ((N / u : ℕ) : ℝ) ^ 2 ≤ ((N : ℝ) / (u : ℝ)) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (N / u)]
    have hsub : 0 ≤ (u.totient : ℝ) * (((N : ℝ) / (u : ℝ)) ^ 2 - ((N / u : ℕ) : ℝ) ^ 2) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hsq_le)
    linarith

/-- Singular-matrix box count asymptotic in terms of $\pi^2$: there exists $C > 0$ such that
$|T(0, N) - (96 / \pi^2) N^2 \log N| \le C N^2$ for all $N \ge 1$. -/
theorem exists_abs_matrixDetCount_zero_sub_pi_sq_le :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      |(matrixDetCount 0 N : ℝ) - (96 / Real.pi ^ 2) * (N : ℝ) ^ 2 * Real.log (N : ℝ)| ≤
        C * (N : ℝ) ^ 2 := by
  obtain ⟨C₀, hC₀, htot⟩ := exists_abs_sum_totient_div_sq_sub_le
  refine ⟨65 + 16 * C₀, by positivity, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsplit_one :
      (∑ u ∈ Finset.Icc 1 N, (u.totient : ℝ) * (((N / u : ℕ) : ℝ) ^ 2)) =
        (N : ℝ) ^ 2 + ∑ u ∈ Finset.Icc 2 N, (u.totient : ℝ) * (((N / u : ℕ) : ℝ) ^ 2) := by
    have hset : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp)]
    simp [Nat.div_one]
  have hcount :
      (matrixDetCount 0 N : ℝ) =
        (zeroDetBoundaryCount N : ℝ) - 8 * (N : ℝ) ^ 2 +
          16 * ∑ u ∈ Finset.Icc 1 N, (u.totient : ℝ) * (((N / u : ℕ) : ℝ) ^ 2) := by
    have hnat : matrixDetCount 0 N =
        zeroDetBoundaryCount N +
          8 * (N ^ 2 + 2 * ∑ u ∈ Finset.Icc 2 N, u.totient * (N / u) ^ 2) := by
      rw [matrixDetCount_zero_eq_boundary_add_nonzero, zeroDetNonzeroCount_eq_eight_mul,
        posDetQuadrupleCount_eq_sq_add_two_mul_sum]
    have hcast : (matrixDetCount 0 N : ℝ) =
        (zeroDetBoundaryCount N : ℝ) +
          8 * ((N : ℝ) ^ 2 +
            2 * ∑ u ∈ Finset.Icc 2 N, (u.totient : ℝ) * (((N / u : ℕ) : ℝ) ^ 2)) := by
      exact_mod_cast hnat
    linarith
  have hrew :
      (matrixDetCount 0 N : ℝ) - (96 / Real.pi ^ 2) * (N : ℝ) ^ 2 * Real.log (N : ℝ) =
        ((zeroDetBoundaryCount N : ℝ) - 8 * (N : ℝ) ^ 2) +
          16 * (∑ u ∈ Finset.Icc 1 N, (u.totient : ℝ) * (((N / u : ℕ) : ℝ) ^ 2) -
            (N : ℝ) ^ 2 * ∑ u ∈ Finset.Icc 1 N, (u.totient : ℝ) / (u : ℝ) ^ 2) +
          16 * (N : ℝ) ^ 2 * (∑ u ∈ Finset.Icc 1 N, (u.totient : ℝ) / (u : ℝ) ^ 2 -
            (6 / Real.pi ^ 2) * Real.log (N : ℝ)) := by
    rw [hcount]
    ring
  have hbnd_le : (zeroDetBoundaryCount N : ℝ) ≤ 25 * (N : ℝ) ^ 2 := by
    have h1 : (zeroDetBoundaryCount N : ℝ) ≤ ((4 * N + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast zeroDetBoundaryCount_le N
    push_cast at h1
    nlinarith
  have hterm1 : |(zeroDetBoundaryCount N : ℝ) - 8 * (N : ℝ) ^ 2| ≤ 33 * (N : ℝ) ^ 2 := by
    rw [abs_le]
    have hnonneg : (0 : ℝ) ≤ (zeroDetBoundaryCount N : ℝ) := Nat.cast_nonneg _
    have hsq : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg (N : ℝ)
    constructor <;> linarith
  have hterm2 :
      |16 * (∑ u ∈ Finset.Icc 1 N, (u.totient : ℝ) * (((N / u : ℕ) : ℝ) ^ 2) -
          (N : ℝ) ^ 2 * ∑ u ∈ Finset.Icc 1 N, (u.totient : ℝ) / (u : ℝ) ^ 2)| ≤
        32 * (N : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 16)]
    linarith [abs_sum_totient_floor_sq_sub_le N]
  have hterm3 :
      |16 * (N : ℝ) ^ 2 * (∑ u ∈ Finset.Icc 1 N, (u.totient : ℝ) / (u : ℝ) ^ 2 -
          (6 / Real.pi ^ 2) * Real.log (N : ℝ))| ≤
        16 * C₀ * (N : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 16 * (N : ℝ) ^ 2)]
    calc 16 * (N : ℝ) ^ 2 *
          |∑ u ∈ Finset.Icc 1 N, (u.totient : ℝ) / (u : ℝ) ^ 2 -
            (6 / Real.pi ^ 2) * Real.log (N : ℝ)|
        ≤ 16 * (N : ℝ) ^ 2 * C₀ :=
          mul_le_mul_of_nonneg_left (htot N hN) (by positivity)
      _ = 16 * C₀ * (N : ℝ) ^ 2 := by ring
  rw [hrew]
  have ha1 := abs_add_le
    (((zeroDetBoundaryCount N : ℝ) - 8 * (N : ℝ) ^ 2) +
      16 * (∑ u ∈ Finset.Icc 1 N, (u.totient : ℝ) * (((N / u : ℕ) : ℝ) ^ 2) -
        (N : ℝ) ^ 2 * ∑ u ∈ Finset.Icc 1 N, (u.totient : ℝ) / (u : ℝ) ^ 2))
    (16 * (N : ℝ) ^ 2 * (∑ u ∈ Finset.Icc 1 N, (u.totient : ℝ) / (u : ℝ) ^ 2 -
      (6 / Real.pi ^ 2) * Real.log (N : ℝ)))
  have ha2 := abs_add_le
    ((zeroDetBoundaryCount N : ℝ) - 8 * (N : ℝ) ^ 2)
    (16 * (∑ u ∈ Finset.Icc 1 N, (u.totient : ℝ) * (((N / u : ℕ) : ℝ) ^ 2) -
      (N : ℝ) ^ 2 * ∑ u ∈ Finset.Icc 1 N, (u.totient : ℝ) / (u : ℝ) ^ 2))
  linarith

/-- Singular-matrix box count asymptotic in terms of $\zeta(2)$: there exists $C > 0$ such that
$|T(0, N) - (16 / \zeta(2)) N^2 \log N| \le C N^2$ for all $N \ge 1$. -/
theorem exists_abs_matrixDetCount_zero_sub_le :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      |(matrixDetCount 0 N : ℝ) - (16 / (riemannZeta 2).re) * (N : ℝ) ^ 2 * Real.log (N : ℝ)| ≤
        C * (N : ℝ) ^ 2 := by
  have hzeta : 16 / (riemannZeta 2).re = 96 / Real.pi ^ 2 := by
    rw [riemannZeta_two]
    have hre : (((Real.pi : ℂ) ^ 2 / 6)).re = Real.pi ^ 2 / 6 := by norm_cast
    rw [hre]
    ring
  simpa only [hzeta] using exists_abs_matrixDetCount_zero_sub_pi_sq_le

end Papers.arxiv_2509_20259

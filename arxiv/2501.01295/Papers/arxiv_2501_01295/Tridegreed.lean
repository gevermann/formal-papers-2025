module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hicham Saber, Tariq Alraqad, Akbar Ali,
   Abdulaziz M. Alanazi, Zahid Raza, "On a Conjecture Concerning the Complementary Second Zagreb
   Index", arXiv:2501.01295 (v1), https://arxiv.org/abs/2501.01295. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2501_01295.Bidegreed

/-!
# Connected Tridegreed Graphs of Maximum Degree $n - 1$

Complete formalization (under standard Lean axioms) of the weighted squared-difference inequality
and the strict upper bound on the complementary second Zagreb index of connected tridegreed graphs
of maximum degree $n - 1$ from Section 2 (lines 386–445) of H. Saber, T. Alraqad, A. Ali,
A. M. Alanazi, and Z. Raza, *On a Conjecture Concerning the Complementary Second Zagreb Index*
(`arXiv:2501.01295v1`):

1. **Weighted squared-difference inequalities**: exact algebraic deficit identity, sharp upper
   bound $a (z^2 - y^2) + b (z^2 - x^2) + c (y^2 - x^2) \le (b + \max\{a, c\}) (z^2 - x^2)$ for
   $0 \le x \le y \le z$ and arbitrary real weights $a, b, c$ (together with the nonnegative-weight
   two-sided form), equality characterization $a = c$ when $0 \le x < y < z$, strict inequality when
   $a \ne c$, and natural-number specializations.
2. **Degree-fiber structure and $cM_2$ expansion for tridegreed graphs**: connectedness and
   degree-finset characterizations of tridegreed graphs of maximum degree $n - 1$, degree-fiber
   cardinality and inter-fiber edge bounds ($\nu_1 + \nu_2 + \nu_3 = n$, $1 \le \nu_3 \le d_1 \le
   n - 3$, $a_{1,2} \le \nu_1 (d_1 - \nu_3)$, and neighborhood bounds inside $V_2$), and the exact
   natural and real formulas
   $cM_2(G) = \nu_3 \nu_2 ((n - 1)^2 - d_2^2) + \nu_3 \nu_1 ((n - 1)^2 - d_1^2) +
   a_{1,2} (d_2^2 - d_1^2)$.
3. **Strict domination by a split join $K_t + \overline{K}_{n - t}$ with $\frac{3}{10} n < t <
   \frac{4}{10} n$**: all casewise inequalities of the tridegreed proof together with a purely
   algebraic gap analysis at the four boundary multiples $n \in \{15, 20, 25, 30\}$, establishing
   unconditionally for every $n \ge 11$ that every tridegreed $n$-order graph $G$ with degree set
   $\{d_1, d_2, n - 1\}$ ($d_1 < d_2 < n - 1$) satisfies
   $cM_2(G) < cM_2(K_t + \overline{K}_{n - t})$ for some $t \in (\frac{3}{10} n, \frac{4}{10} n)$.
   As consequences, no such tridegreed graph can be a connected $cM_2$-maximizer, and every
   connected $cM_2$-maximizer of order $n \ge 11$ with maximum degree $n - 1$ and at most $3$
   distinct vertex degrees is isomorphic to $K_k + \overline{K}_{n - k}$ with
   $k < \lceil n / 2 \rceil$.
4. **Concrete non-vacuity witnesses**: explicit connected tridegreed graphs `tridegreedWitness11` on
   `Fin 11` (degree set $\{2, 8, 10\}$, $cM_2 = 480 < 2352 = cM_2(K_4 + \overline{K}_7)$) and
   `tridegreedBoundaryWitness15` on `Fin 15` (degree set $\{6, 7, 14\}$, attaining the maximal
   tridegreed value $cM_2 = 8484 < 8550 = cM_2(K_5 + \overline{K}_{10})$ at the boundary order
   $n = 15$).

## Main declarations

- `Papers.arxiv_2501_01295.weighted_sq_diff_triple_deficit_eq`,
  `Papers.arxiv_2501_01295.weighted_sq_diff_triple_le`,
  `Papers.arxiv_2501_01295.weighted_sq_diff_triple_nonneg_and_le`,
  `Papers.arxiv_2501_01295.weighted_sq_diff_triple_eq_iff`,
  `Papers.arxiv_2501_01295.weighted_sq_diff_triple_lt_of_ne`
- `Papers.arxiv_2501_01295.IsTridegreed.connected_of_maxDegree_eq_card_sub_one`,
  `Papers.arxiv_2501_01295.IsTridegreed.exists_minDegree_lt_lt_maxDegree`,
  `Papers.arxiv_2501_01295.exists_degreeFinset_triple_eq_card_sub_one_iff`,
  `Papers.arxiv_2501_01295.tridegreed_degreeFiber_bounds`,
  `complementarySecondZagrebIndexNat_eq_of_degreeFinset_triple_maxDegree`,
  `complementarySecondZagrebIndex_eq_of_degreeFinset_triple_maxDegree`
- `complementarySecondZagrebIndex_lt_splitCliqueIndepJoin_of_degreeFinset_triple`,
  `Papers.arxiv_2501_01295.tridegreed_complementarySecondZagrebIndex_lt_splitCliqueIndepJoin`,
  `Papers.arxiv_2501_01295.not_isConnectedCM2Maximizer_of_isTridegreed_maxDegree`,
  `Papers.arxiv_2501_01295.maximizer_iso_splitCliqueIndepJoin_of_degreeComplexity_le_three`
- `Papers.arxiv_2501_01295.tridegreedWitness11`,
  `Papers.arxiv_2501_01295.tridegreedWitness11_lt_splitCliqueIndepJoin`,
  `Papers.arxiv_2501_01295.tridegreedBoundaryWitness15`,
  `Papers.arxiv_2501_01295.tridegreedBoundaryWitness15_lt_splitCliqueIndepJoin`

## Source correspondence

- Section 2, Lemma 6 (lines 388–400):
  `weighted_sq_diff_triple_deficit_eq`, `weighted_sq_diff_triple_le`,
  `weighted_sq_diff_triple_nonneg_and_le`, `weighted_sq_diff_triple_eq_iff`,
  `weighted_sq_diff_triple_lt_of_ne`, `weighted_sq_diff_triple_nat_le`,
  `weighted_sq_diff_triple_nat_lt_of_ne`.
- Section 2, Eq. (7) (lines 412–414) and degree-fiber bounds
  (lines 420, 428, 440):
  `tridegreed_degreeFiber_bounds`,
  `complementarySecondZagrebIndexNat_eq_of_degreeFinset_triple_maxDegree`,
  `complementarySecondZagrebIndex_eq_of_degreeFinset_triple_maxDegree`.
- Section 2, Proposition 7 (Eqs. (7)–(11), lines 407–445):
  `complementarySecondZagrebIndex_lt_of_interFiberEdgeCount_lt`,
  `complementarySecondZagrebIndex_le_of_mul_le_interFiberEdgeCount`,
  `complementarySecondZagrebIndex_lt_splitCliqueIndepJoin_of_case21_strict`,
  `complementarySecondZagrebIndex_eq_splitCliqueIndepJoin_of_case21_eq`,
  `complementarySecondZagrebIndex_lt_splitCliqueIndepJoin_of_lt_add_degreeFiber`,
  `complementarySecondZagrebIndex_lt_splitCliqueIndepJoin_of_degreeFinset_triple`,
  `tridegreed_complementarySecondZagrebIndex_lt_splitCliqueIndepJoin`,
  `not_isConnectedCM2Maximizer_of_isTridegreed_maxDegree`,
  `maximizer_iso_splitCliqueIndepJoin_of_degreeComplexity_le_three`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2501_01295

/-! ### 1. Weighted Squared-Difference Inequalities -/

section WeightedSqDiff

/-- Exact algebraic deficit between $(b + \max\{a, c\})(z^2 - x^2)$ and
$a(z^2 - y^2) + b(z^2 - x^2) + c(y^2 - x^2)$ for arbitrary real numbers. -/
theorem weighted_sq_diff_triple_deficit_eq (x y z a b c : ℝ) :
    (b + max a c) * (z ^ 2 - x ^ 2) -
        (a * (z ^ 2 - y ^ 2) + b * (z ^ 2 - x ^ 2) + c * (y ^ 2 - x ^ 2)) =
      (max a c - a) * (z ^ 2 - y ^ 2) + (max a c - c) * (y ^ 2 - x ^ 2) := by
  ring

/-- For $0 \le x \le y \le z$ and any real weights $a, b, c \in \mathbb{R}$ (with no sign
restriction needed on $a, b, c$),
$a(z^2 - y^2) + b(z^2 - x^2) + c(y^2 - x^2) \le (b + \max\{a, c\})(z^2 - x^2)$. -/
theorem weighted_sq_diff_triple_le {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (a b c : ℝ) :
    a * (z ^ 2 - y ^ 2) + b * (z ^ 2 - x ^ 2) + c * (y ^ 2 - x ^ 2) ≤
      (b + max a c) * (z ^ 2 - x ^ 2) := by
  have hy : 0 ≤ y := le_trans hx hxy
  have hxy2 : 0 ≤ y ^ 2 - x ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hx hxy 2)
  have hyz2 : 0 ≤ z ^ 2 - y ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hy hyz 2)
  have ha_max : 0 ≤ max a c - a := sub_nonneg.mpr (le_max_left a c)
  have hc_max : 0 ≤ max a c - c := sub_nonneg.mpr (le_max_right a c)
  have hnonneg : 0 ≤ (max a c - a) * (z ^ 2 - y ^ 2) + (max a c - c) * (y ^ 2 - x ^ 2) :=
    add_nonneg (mul_nonneg ha_max hyz2) (mul_nonneg hc_max hxy2)
  linarith [weighted_sq_diff_triple_deficit_eq x y z a b c]

/-- Two-sided inequality for $0 \le x \le y \le z$ and nonnegative real weights $a, b, c \ge 0$:
$0 \le a(z^2 - y^2) + b(z^2 - x^2) + c(y^2 - x^2) \le (b + \max\{a, c\})(z^2 - x^2)$. -/
theorem weighted_sq_diff_triple_nonneg_and_le {x y z a b c : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hyz : y ≤ z) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ a * (z ^ 2 - y ^ 2) + b * (z ^ 2 - x ^ 2) + c * (y ^ 2 - x ^ 2) ∧
      a * (z ^ 2 - y ^ 2) + b * (z ^ 2 - x ^ 2) + c * (y ^ 2 - x ^ 2) ≤
        (b + max a c) * (z ^ 2 - x ^ 2) := by
  have hy : 0 ≤ y := le_trans hx hxy
  have hxz : x ≤ z := le_trans hxy hyz
  have hxy2 : 0 ≤ y ^ 2 - x ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hx hxy 2)
  have hxz2 : 0 ≤ z ^ 2 - x ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hx hxz 2)
  have hyz2 : 0 ≤ z ^ 2 - y ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hy hyz 2)
  exact ⟨add_nonneg (add_nonneg (mul_nonneg ha hyz2) (mul_nonneg hb hxz2)) (mul_nonneg hc hxy2),
    weighted_sq_diff_triple_le hx hxy hyz a b c⟩

/-- When $0 \le x < y < z$, equality holds in `weighted_sq_diff_triple_le` if and only if
$a = c$. -/
theorem weighted_sq_diff_triple_eq_iff {x y z : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z)
    (a b c : ℝ) :
    a * (z ^ 2 - y ^ 2) + b * (z ^ 2 - x ^ 2) + c * (y ^ 2 - x ^ 2) =
        (b + max a c) * (z ^ 2 - x ^ 2) ↔ a = c := by
  have hy : 0 ≤ y := le_of_lt (lt_of_le_of_lt hx hxy)
  have hxy2 : 0 < y ^ 2 - x ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hxy hx (by decide))
  have hyz2 : 0 < z ^ 2 - y ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hyz hy (by decide))
  refine ⟨fun heq ↦ ?_, fun hac ↦ by subst hac; rw [max_self]; ring⟩
  have hdef := weighted_sq_diff_triple_deficit_eq x y z a b c
  have hzero : (max a c - a) * (z ^ 2 - y ^ 2) + (max a c - c) * (y ^ 2 - x ^ 2) = 0 := by
    linarith
  have ha_max : 0 ≤ max a c - a := sub_nonneg.mpr (le_max_left a c)
  have hc_max : 0 ≤ max a c - c := sub_nonneg.mpr (le_max_right a c)
  have ha_eq : max a c = a := by nlinarith
  have hc_eq : max a c = c := by nlinarith
  exact ha_eq.symm.trans hc_eq

/-- Strict weighted squared-difference inequality: if $0 \le x < y < z$ and $a \ne c$, then
$a(z^2 - y^2) + b(z^2 - x^2) + c(y^2 - x^2) < (b + \max\{a, c\})(z^2 - x^2)$. -/
theorem weighted_sq_diff_triple_lt_of_ne {x y z : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z)
    {a c : ℝ} (b : ℝ) (hac : a ≠ c) :
    a * (z ^ 2 - y ^ 2) + b * (z ^ 2 - x ^ 2) + c * (y ^ 2 - x ^ 2) <
      (b + max a c) * (z ^ 2 - x ^ 2) :=
  lt_of_le_of_ne (weighted_sq_diff_triple_le hx (le_of_lt hxy) (le_of_lt hyz) a b c)
    (mt (weighted_sq_diff_triple_eq_iff hx hxy hyz a b c).mp hac)

/-- Natural-number version of `weighted_sq_diff_triple_le` for $x \le y \le z$ in $\mathbb{N}$. -/
theorem weighted_sq_diff_triple_nat_le {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z) (a b c : ℕ) :
    a * (z ^ 2 - y ^ 2) + b * (z ^ 2 - x ^ 2) + c * (y ^ 2 - x ^ 2) ≤
      (b + max a c) * (z ^ 2 - x ^ 2) := by
  have hxy2 : x ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hxy 2
  have hyz2 : y ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left hyz 2
  have hxz2 : x ^ 2 ≤ z ^ 2 := le_trans hxy2 hyz2
  have hreal := weighted_sq_diff_triple_le (Nat.cast_nonneg x) (Nat.cast_le.mpr hxy)
    (Nat.cast_le.mpr hyz) (a : ℝ) (b : ℝ) (c : ℝ)
  have hcast : (((a * (z ^ 2 - y ^ 2) + b * (z ^ 2 - x ^ 2) + c * (y ^ 2 - x ^ 2) : ℕ) : ℝ)) ≤
      (((b + max a c) * (z ^ 2 - x ^ 2) : ℕ) : ℝ) := by
    push_cast [hxy2, hyz2, hxz2]
    exact hreal
  exact Nat.cast_le.mp hcast

/-- Strict natural-number version of `weighted_sq_diff_triple_lt_of_ne` for $x < y < z$ and
$a \ne c$ in $\mathbb{N}$. -/
theorem weighted_sq_diff_triple_nat_lt_of_ne {x y z : ℕ} (hxy : x < y) (hyz : y < z) {a c : ℕ}
    (b : ℕ) (hac : a ≠ c) :
    a * (z ^ 2 - y ^ 2) + b * (z ^ 2 - x ^ 2) + c * (y ^ 2 - x ^ 2) <
      (b + max a c) * (z ^ 2 - x ^ 2) := by
  have hxy2 : x ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left (le_of_lt hxy) 2
  have hyz2 : y ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left (le_of_lt hyz) 2
  have hxz2 : x ^ 2 ≤ z ^ 2 := le_trans hxy2 hyz2
  have hreal := weighted_sq_diff_triple_lt_of_ne (Nat.cast_nonneg x) (Nat.cast_lt.mpr hxy)
    (Nat.cast_lt.mpr hyz) (b : ℝ) (Nat.cast_injective.ne hac)
  have hcast : (((a * (z ^ 2 - y ^ 2) + b * (z ^ 2 - x ^ 2) + c * (y ^ 2 - x ^ 2) : ℕ) : ℝ)) <
      (((b + max a c) * (z ^ 2 - x ^ 2) : ℕ) : ℝ) := by
    push_cast [hxy2, hyz2, hxz2]
    exact hreal
  exact Nat.cast_lt.mp hcast

end WeightedSqDiff

/-! ### 2. Degree-Fiber Structure and $cM_2$ Expansion for Tridegreed Graphs -/

section TridegreedStructure
variable {V : Type*} [Fintype V]

/-- Every tridegreed graph has a nonempty vertex type. -/
theorem IsTridegreed.nonempty {G : SimpleGraph V} [DecidableRel G.Adj] (h : IsTridegreed G) :
    Nonempty V := by
  by_contra hemp
  have h0 := G.degreeComplexity_eq_zero_iff.mpr (not_nonempty_iff.mp hemp)
  rw [isTridegreed_iff] at h
  omega

/-- Every tridegreed graph whose maximum degree is `Fintype.card V - 1` is connected. -/
theorem IsTridegreed.connected_of_maxDegree_eq_card_sub_one {G : SimpleGraph V}
    [DecidableRel G.Adj] (htri : IsTridegreed G) (hmax : G.maxDegree = Fintype.card V - 1) :
    G.Connected := by
  have hne : Nonempty V := htri.nonempty
  obtain ⟨u₀, hu₀⟩ := @maxDegreeVerts_nonempty V _ hne G _
  have hu₀_deg : G.degree u₀ = Fintype.card V - 1 :=
    ((mem_maxDegreeVerts_iff G u₀).mp hu₀).trans hmax
  have hreach : ∀ x : V, G.Reachable u₀ x := fun x ↦ by
    by_cases hxu : u₀ = x
    · rw [hxu]
    · exact SimpleGraph.Adj.reachable (((G.degree_eq_card_sub_one u₀).mp hu₀_deg) hxu)
  exact @SimpleGraph.Connected.mk V G (fun x y ↦ (hreach x).symm.trans (hreach y)) hne

/-- Every tridegreed graph `G` has `G.degreeFinset = {G.minDegree, d₂, G.maxDegree}` for a unique
intermediate degree `d₂` satisfying `G.minDegree < d₂ < G.maxDegree`. -/
theorem IsTridegreed.exists_minDegree_lt_lt_maxDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    (htri : IsTridegreed G) :
    ∃ d₂ : ℕ, G.minDegree < d₂ ∧ d₂ < G.maxDegree ∧
      G.degreeFinset = {G.minDegree, d₂, G.maxDegree} := by
  have : Nonempty V := htri.nonempty
  obtain ⟨d₁, d₂, d₃, hd₁₂, hd₂₃, hset⟩ := (isTridegreed_iff_exists_degreeFinset G).mp htri
  have hmin_mem : G.minDegree ∈ ({d₁, d₂, d₃} : Finset ℕ) :=
    hset ▸ G.minDegree_mem_degreeFinset
  have hmax_mem : G.maxDegree ∈ ({d₁, d₂, d₃} : Finset ℕ) :=
    hset ▸ G.maxDegree_mem_degreeFinset
  obtain ⟨v₁, hv₁⟩ := (G.mem_degreeFinset_iff d₁).mp
    (hset.symm ▸ Finset.mem_insert_self d₁ _)
  obtain ⟨v₃, hv₃⟩ := (G.mem_degreeFinset_iff d₃).mp
    (hset.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self d₃)))
  have hmin_le : G.minDegree ≤ d₁ := hv₁ ▸ G.minDegree_le_degree v₁
  have hmax_ge : d₃ ≤ G.maxDegree := hv₃ ▸ G.degree_le_maxDegree v₃
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmin_mem hmax_mem
  have hd₁_eq : d₁ = G.minDegree := by omega
  have hd₃_eq : d₃ = G.maxDegree := by omega
  subst hd₁_eq hd₃_eq
  exact ⟨d₂, hd₁₂, hd₂₃, hset⟩

/-- Equivalence between having degree finset `{d₁, d₂, d₃}` with `d₁ < d₂ < d₃ = n - 1` on an
`n`-vertex graph and satisfying `IsTridegreed G ∧ G.Connected ∧ G.maxDegree = n - 1`. -/
theorem exists_degreeFinset_triple_eq_card_sub_one_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (hcard : Fintype.card V = n) :
    (∃ d₁ d₂ d₃ : ℕ, G.degreeFinset = {d₁, d₂, d₃} ∧ d₁ < d₂ ∧ d₂ < d₃ ∧ d₃ = n - 1) ↔
      IsTridegreed G ∧ G.Connected ∧ G.maxDegree = n - 1 := by
  refine ⟨?_, fun ⟨htri, _, hmax⟩ ↦ ?_⟩
  · rintro ⟨d₁, d₂, d₃, hset, hd₁₂, hd₂₃, hd₃⟩
    have htri : IsTridegreed G :=
      (isTridegreed_iff_exists_degreeFinset G).mpr ⟨d₁, d₂, d₃, hd₁₂, hd₂₃, hset⟩
    obtain ⟨w, hw⟩ := (G.mem_degreeFinset_iff d₃).mp
      (hset.symm ▸ Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self d₃)))
    have hmax_le : G.maxDegree ≤ n - 1 := by
      apply G.maxDegree_le_of_forall_degree_le
      intro u
      have hlt : G.degree u < n := hcard ▸ G.degree_lt_card_verts u
      omega
    have hge_max : n - 1 ≤ G.maxDegree := by
      have hle := G.degree_le_maxDegree w
      omega
    have hmax : G.maxDegree = n - 1 := le_antisymm hmax_le hge_max
    exact ⟨htri, htri.connected_of_maxDegree_eq_card_sub_one (hcard.symm ▸ hmax), hmax⟩
  · obtain ⟨d₂, hd₁₂, hd₂₃, hset⟩ := htri.exists_minDegree_lt_lt_maxDegree
    exact ⟨G.minDegree, d₂, n - 1, hmax ▸ hset, hd₁₂, hmax ▸ hd₂₃, rfl⟩

private lemma neighborFinset_inter_degreeFiber_card_sub_one [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n d d₃ : ℕ} (hcard : Fintype.card V = n) (hd : d < n - 1)
    (hd₃ : d₃ = n - 1) {u : V} (hu : u ∈ degreeFiber G d) :
    G.neighborFinset u ∩ degreeFiber G d₃ = degreeFiber G d₃ := by
  ext w
  simp only [Finset.mem_inter, G.mem_neighborFinset, mem_degreeFiber_iff, and_iff_right_iff_imp]
  intro hw
  have hu_deg : G.degree u = d := (mem_degreeFiber_iff G d u).mp hu
  have hw_deg : G.degree w = Fintype.card V - 1 := by rw [hw, hd₃, hcard]
  have hwu : w ≠ u := fun h ↦ by subst h; omega
  exact (((G.degree_eq_card_sub_one w).mp hw_deg) hwu).symm

private lemma degree_eq_add_three_neighborFinset_inter [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d₁ d₂ d₃ : ℕ} (hdeg_set : G.degreeFinset = {d₁, d₂, d₃})
    (hd₁₂ : d₁ < d₂) (hd₂₃ : d₂ < d₃) (u : V) :
    G.degree u =
      #(G.neighborFinset u ∩ degreeFiber G d₁) +
        #(G.neighborFinset u ∩ degreeFiber G d₂) +
        #(G.neighborFinset u ∩ degreeFiber G d₃) := by
  rw [degree_eq_sum_degreeFinset_card_neighborFinset_inter G u, hdeg_set,
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_pair (by omega : d₂ ≠ d₃), Nat.add_assoc]

/-- Fundamental cardinality, degree, and inter-fiber edge inequalities for any `n`-order graph `G`
with `G.degreeFinset = {d₁, d₂, d₃}` and `d₁ < d₂ < d₃ = n - 1`. -/
theorem tridegreed_degreeFiber_bounds {G : SimpleGraph V} [DecidableRel G.Adj] {n d₁ d₂ d₃ : ℕ}
    (hcard : Fintype.card V = n) (hdeg_set : G.degreeFinset = {d₁, d₂, d₃})
    (hd₁₂ : d₁ < d₂) (hd₂₃ : d₂ < d₃) (hd₃ : d₃ = n - 1) :
    1 ≤ #(degreeFiber G d₁) ∧
      1 ≤ #(degreeFiber G d₂) ∧
      1 ≤ #(degreeFiber G d₃) ∧
      #(degreeFiber G d₁) + #(degreeFiber G d₂) + #(degreeFiber G d₃) = n ∧
      4 ≤ n ∧
      #(degreeFiber G d₃) ≤ d₁ ∧
      d₁ ≤ n - 3 ∧
      d₂ ≤ n - 2 ∧
      interFiberEdgeCount G d₁ d₂ ≤ #(degreeFiber G d₁) * #(degreeFiber G d₂) ∧
      interFiberEdgeCount G d₁ d₂ ≤ #(degreeFiber G d₁) * (d₁ - #(degreeFiber G d₃)) ∧
      interFiberEdgeCount G d₁ d₂ + #(degreeFiber G d₂) * #(degreeFiber G d₃) ≤
        #(degreeFiber G d₂) * d₂ ∧
      #(degreeFiber G d₂) * d₂ ≤
        interFiberEdgeCount G d₁ d₂ +
          #(degreeFiber G d₂) * (#(degreeFiber G d₂) - 1 + #(degreeFiber G d₃)) := by
  classical
  have hmem₁ : d₁ ∈ G.degreeFinset := hdeg_set.symm ▸ Finset.mem_insert_self d₁ _
  have hmem₂ : d₂ ∈ G.degreeFinset :=
    hdeg_set.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self d₂ _)
  have hmem₃ : d₃ ∈ G.degreeFinset :=
    hdeg_set.symm ▸ Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self d₃))
  obtain ⟨u₁, hu₁⟩ := (G.mem_degreeFinset_iff d₁).mp hmem₁
  obtain ⟨u₂, hu₂⟩ := (G.mem_degreeFinset_iff d₂).mp hmem₂
  obtain ⟨u₃, hu₃⟩ := (G.mem_degreeFinset_iff d₃).mp hmem₃
  have hν₁ : 1 ≤ #(degreeFiber G d₁) :=
    Finset.Nonempty.card_pos ⟨u₁, (mem_degreeFiber_iff G d₁ u₁).mpr hu₁⟩
  have hν₂ : 1 ≤ #(degreeFiber G d₂) :=
    Finset.Nonempty.card_pos ⟨u₂, (mem_degreeFiber_iff G d₂ u₂).mpr hu₂⟩
  have hν₃ : 1 ≤ #(degreeFiber G d₃) :=
    Finset.Nonempty.card_pos ⟨u₃, (mem_degreeFiber_iff G d₃ u₃).mpr hu₃⟩
  have hsum := sum_degreeFinset_card_degreeFiber G
  rw [hdeg_set,
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_pair (by omega : d₂ ≠ d₃), hcard, ← Nat.add_assoc] at hsum
  have hd₁_lt : d₁ < n - 1 := by omega
  have hd₂_lt : d₂ < n - 1 := by omega
  have hu₁_split : ∀ u ∈ degreeFiber G d₁,
      d₁ = #(G.neighborFinset u ∩ degreeFiber G d₁) +
        #(G.neighborFinset u ∩ degreeFiber G d₂) + #(degreeFiber G d₃) := fun u hu ↦ by
    have hdeg := degree_eq_add_three_neighborFinset_inter G hdeg_set hd₁₂ hd₂₃ u
    rw [(mem_degreeFiber_iff G d₁ u).mp hu,
      neighborFinset_inter_degreeFiber_card_sub_one G hcard hd₁_lt hd₃ hu] at hdeg
    exact hdeg
  have hν₃_le_d₁ : #(degreeFiber G d₃) ≤ d₁ := by
    have h := hu₁_split u₁ ((mem_degreeFiber_iff G d₁ u₁).mpr hu₁)
    omega
  have ha₁₂_le_sub :
      interFiberEdgeCount G d₁ d₂ ≤ #(degreeFiber G d₁) * (d₁ - #(degreeFiber G d₃)) := by
    rw [interFiberEdgeCount_eq_sum_card_neighborFinset_inter G (ne_of_lt hd₁₂)]
    have hle : ∑ u ∈ degreeFiber G d₁, #(G.neighborFinset u ∩ degreeFiber G d₂) ≤
        ∑ _ ∈ degreeFiber G d₁, (d₁ - #(degreeFiber G d₃)) :=
      Finset.sum_le_sum fun u hu ↦ by have h := hu₁_split u hu; omega
    rwa [Finset.sum_const, smul_eq_mul] at hle
  have hu₂_split : ∀ v ∈ degreeFiber G d₂,
      d₂ = #(G.neighborFinset v ∩ degreeFiber G d₁) +
        #(G.neighborFinset v ∩ degreeFiber G d₂) + #(degreeFiber G d₃) := fun v hv ↦ by
    have hdeg := degree_eq_add_three_neighborFinset_inter G hdeg_set hd₁₂ hd₂₃ v
    rw [(mem_degreeFiber_iff G d₂ v).mp hv,
      neighborFinset_inter_degreeFiber_card_sub_one G hcard hd₂_lt hd₃ hv] at hdeg
    exact hdeg
  have hu₂_self_le : ∀ v ∈ degreeFiber G d₂,
      #(G.neighborFinset v ∩ degreeFiber G d₂) ≤ #(degreeFiber G d₂) - 1 := fun v hv ↦ by
    have hsub : G.neighborFinset v ∩ degreeFiber G d₂ ⊆ (degreeFiber G d₂).erase v := fun w hw ↦ by
      rcases Finset.mem_inter.mp hw with ⟨hwN, hwF⟩
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v w).mp hwN)).symm, hwF⟩
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hv)
  have hsum_V₂ : #(degreeFiber G d₂) * d₂ =
      interFiberEdgeCount G d₁ d₂ +
        (∑ v ∈ degreeFiber G d₂, #(G.neighborFinset v ∩ degreeFiber G d₂)) +
        #(degreeFiber G d₂) * #(degreeFiber G d₃) := by
    have hc : ∑ _ ∈ degreeFiber G d₂, d₂ = #(degreeFiber G d₂) * d₂ := by
      rw [Finset.sum_const, smul_eq_mul]
    rw [← hc, Finset.sum_congr rfl hu₂_split, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← interFiberEdgeCount_eq_sum_card_neighborFinset_inter G (ne_of_gt hd₁₂),
      interFiberEdgeCount_comm G d₂ d₁, Finset.sum_const, smul_eq_mul]
  have hsum_self_le :
      ∑ v ∈ degreeFiber G d₂, #(G.neighborFinset v ∩ degreeFiber G d₂) ≤
        #(degreeFiber G d₂) * (#(degreeFiber G d₂) - 1) := by
    have hle := Finset.sum_le_sum hu₂_self_le
    rwa [Finset.sum_const, smul_eq_mul] at hle
  refine ⟨hν₁, hν₂, hν₃, hsum, by omega, hν₃_le_d₁, by omega, by omega,
    interFiberEdgeCount_le_mul_card_degreeFiber G (ne_of_lt hd₁₂), ha₁₂_le_sub,
    by omega, ?_⟩
  have hexpand : #(degreeFiber G d₂) * (#(degreeFiber G d₂) - 1 + #(degreeFiber G d₃)) =
      #(degreeFiber G d₂) * (#(degreeFiber G d₂) - 1) +
        #(degreeFiber G d₂) * #(degreeFiber G d₃) := Nat.mul_add _ _ _
  omega

/-- If no edge joins `degreeFiber G d₁` and `degreeFiber G d₂` (`a₁₂ = 0`), then
`2 ≤ #(degreeFiber G d₂)` because every vertex of `degreeFiber G d₂` has at least one neighbor
inside `degreeFiber G d₂`. -/
theorem two_le_card_degreeFiber_two_of_interFiberEdgeCount_eq_zero {G : SimpleGraph V}
    [DecidableRel G.Adj] {n d₁ d₂ d₃ : ℕ} (hcard : Fintype.card V = n)
    (hdeg_set : G.degreeFinset = {d₁, d₂, d₃}) (hd₁₂ : d₁ < d₂) (hd₂₃ : d₂ < d₃)
    (hd₃ : d₃ = n - 1) (ha₀ : interFiberEdgeCount G d₁ d₂ = 0) :
    2 ≤ #(degreeFiber G d₂) := by
  rcases tridegreed_degreeFiber_bounds hcard hdeg_set hd₁₂ hd₂₃ hd₃ with
    ⟨_, hν₂, _, _, _, hν₃_le_d₁, _, _, _, _, _, hhi⟩
  rw [ha₀, Nat.zero_add] at hhi
  have hle : d₂ ≤ #(degreeFiber G d₂) - 1 + #(degreeFiber G d₃) :=
    Nat.le_of_mul_le_mul_left hhi hν₂
  omega

/-- If every vertex of `degreeFiber G d₁` is adjacent to every vertex of `degreeFiber G d₂`
(`a₁₂ = ν₁ * ν₂`), then `2 ≤ #(degreeFiber G d₂)` because a singleton `degreeFiber G d₂` would
force `d₂ = n - 1 = d₃`. -/
theorem two_le_card_degreeFiber_two_of_interFiberEdgeCount_eq_mul {G : SimpleGraph V}
    [DecidableRel G.Adj] {n d₁ d₂ d₃ : ℕ} (hcard : Fintype.card V = n)
    (hdeg_set : G.degreeFinset = {d₁, d₂, d₃}) (hd₁₂ : d₁ < d₂) (hd₂₃ : d₂ < d₃)
    (hd₃ : d₃ = n - 1)
    (ha_eq : interFiberEdgeCount G d₁ d₂ = #(degreeFiber G d₁) * #(degreeFiber G d₂)) :
    2 ≤ #(degreeFiber G d₂) := by
  rcases tridegreed_degreeFiber_bounds hcard hdeg_set hd₁₂ hd₂₃ hd₃ with
    ⟨_, hν₂, _, hsum, _, _, _, hd₂_le, _, _, hlo, _⟩
  have hmul : #(degreeFiber G d₂) * (#(degreeFiber G d₁) + #(degreeFiber G d₃)) ≤
      #(degreeFiber G d₂) * d₂ := by
    calc #(degreeFiber G d₂) * (#(degreeFiber G d₁) + #(degreeFiber G d₃))
        = #(degreeFiber G d₁) * #(degreeFiber G d₂) +
            #(degreeFiber G d₂) * #(degreeFiber G d₃) := by ring
      _ = interFiberEdgeCount G d₁ d₂ + #(degreeFiber G d₂) * #(degreeFiber G d₃) := by rw [ha_eq]
      _ ≤ #(degreeFiber G d₂) * d₂ := hlo
  have hsum_le : #(degreeFiber G d₁) + #(degreeFiber G d₃) ≤ d₂ :=
    Nat.le_of_mul_le_mul_left hmul hν₂
  omega

/-- **Natural-valued tridegreed $cM_2$ expansion** for an `n`-order graph `G` with degree finset
`{d₁, d₂, d₃}` (`d₁ < d₂ < d₃ = n - 1`):
$cM_2(G) = \nu_3 \nu_2 ((n - 1)^2 - d_2^2) + \nu_3 \nu_1 ((n - 1)^2 - d_1^2) +
a_{1,2} (d_2^2 - d_1^2)$. -/
theorem complementarySecondZagrebIndexNat_eq_of_degreeFinset_triple_maxDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {n d₁ d₂ d₃ : ℕ} (hcard : Fintype.card V = n)
    (hdeg_set : G.degreeFinset = {d₁, d₂, d₃}) (hd₁₂ : d₁ < d₂) (hd₂₃ : d₂ < d₃)
    (hd₃ : d₃ = n - 1) :
    complementarySecondZagrebIndexNat G =
      #(degreeFiber G d₃) * #(degreeFiber G d₂) * ((n - 1) ^ 2 - d₂ ^ 2) +
        #(degreeFiber G d₃) * #(degreeFiber G d₁) * ((n - 1) ^ 2 - d₁ ^ 2) +
        interFiberEdgeCount G d₁ d₂ * (d₂ ^ 2 - d₁ ^ 2) := by
  rw [complementarySecondZagrebIndexNat_eq_of_degreeFinset_triple G hd₁₂ hd₂₃ hdeg_set]
  have hd₁_lt : d₁ < Fintype.card V - 1 := by rw [hcard, ← hd₃]; exact hd₁₂.trans hd₂₃
  have hd₂_lt : d₂ < Fintype.card V - 1 := by rw [hcard, ← hd₃]; exact hd₂₃
  have ha₁₃ := interFiberEdgeCount_card_sub_one G hd₁_lt
  have ha₂₃ := interFiberEdgeCount_card_sub_one G hd₂_lt
  rw [hcard, ← hd₃] at ha₁₃ ha₂₃
  rw [ha₁₃, ha₂₃, hd₃]
  ring

/-- **Real-valued tridegreed $cM_2$ expansion** for an `n`-order graph `G` with degree finset
`{d₁, d₂, d₃}` (`d₁ < d₂ < d₃ = n - 1`):
$cM_2(G) = \nu_3 \nu_2 ((n - 1)^2 - d_2^2) + \nu_3 \nu_1 ((n - 1)^2 - d_1^2) +
a_{1,2} (d_2^2 - d_1^2)$. -/
theorem complementarySecondZagrebIndex_eq_of_degreeFinset_triple_maxDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {n d₁ d₂ d₃ : ℕ} (hcard : Fintype.card V = n)
    (hdeg_set : G.degreeFinset = {d₁, d₂, d₃}) (hd₁₂ : d₁ < d₂) (hd₂₃ : d₂ < d₃)
    (hd₃ : d₃ = n - 1) :
    complementarySecondZagrebIndex G =
      (#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₂) : ℝ) *
          (((n - 1 : ℕ) : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) +
        (#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₁) : ℝ) *
          (((n - 1 : ℕ) : ℝ) ^ 2 - (d₁ : ℝ) ^ 2) +
        (interFiberEdgeCount G d₁ d₂ : ℝ) * ((d₂ : ℝ) ^ 2 - (d₁ : ℝ) ^ 2) := by
  rw [← cast_complementarySecondZagrebIndexNat,
    complementarySecondZagrebIndexNat_eq_of_degreeFinset_triple_maxDegree hcard hdeg_set hd₁₂ hd₂₃
      hd₃]
  have hsq₁₂ : d₁ ^ 2 ≤ d₂ ^ 2 := Nat.pow_le_pow_left (le_of_lt hd₁₂) 2
  have hsq₁₃ : d₁ ^ 2 ≤ (n - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hsq₂₃ : d₂ ^ 2 ≤ (n - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  push_cast [hsq₁₂, hsq₁₃, hsq₂₃]
  rfl

end TridegreedStructure

/-! ### 3. Strict Split-Join Domination for Connected Tridegreed Graphs -/

section TridegreedDomination
variable {V : Type*} [Fintype V]

private lemma splitJoin_sub_cm2_case1 {G : SimpleGraph V} [DecidableRel G.Adj] {n d₁ d₂ d₃ : ℕ}
    (hcard : Fintype.card V = n) (hdeg_set : G.degreeFinset = {d₁, d₂, d₃})
    (hd₁₂ : d₁ < d₂) (hd₂₃ : d₂ < d₃) (hd₃ : d₃ = n - 1) :
    complementarySecondZagrebIndex (splitCliqueIndepJoin n #(degreeFiber G d₃)) -
        complementarySecondZagrebIndex G =
      (#(degreeFiber G d₃) : ℝ) * ((#(degreeFiber G d₁) : ℝ) + (#(degreeFiber G d₂) : ℝ)) *
          ((d₁ : ℝ) ^ 2 - (#(degreeFiber G d₃) : ℝ) ^ 2) +
        ((#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₂) : ℝ) -
            (interFiberEdgeCount G d₁ d₂ : ℝ)) *
          ((d₂ : ℝ) ^ 2 - (d₁ : ℝ) ^ 2) := by
  rcases tridegreed_degreeFiber_bounds hcard hdeg_set hd₁₂ hd₂₃ hd₃ with
    ⟨_, _, _, hsum, hn4, _, _, _, _, _, _, _⟩
  have hν₃_le_n : #(degreeFiber G d₃) ≤ n := by omega
  have hsub_cast : ((n - #(degreeFiber G d₃) : ℕ) : ℝ) =
      (#(degreeFiber G d₁) : ℝ) + (#(degreeFiber G d₂) : ℝ) := by
    have hnat : n - #(degreeFiber G d₃) = #(degreeFiber G d₁) + #(degreeFiber G d₂) := by omega
    rw [hnat, Nat.cast_add]
  rw [complementarySecondZagrebIndex_splitCliqueIndepJoin hν₃_le_n, hsub_cast,
    complementarySecondZagrebIndex_eq_of_degreeFinset_triple_maxDegree hcard hdeg_set hd₁₂ hd₂₃
      hd₃]
  ring

private lemma splitJoin_sub_cm2_case21 {G : SimpleGraph V} [DecidableRel G.Adj] {n d₁ d₂ d₃ : ℕ}
    (hcard : Fintype.card V = n) (hdeg_set : G.degreeFinset = {d₁, d₂, d₃})
    (hd₁₂ : d₁ < d₂) (hd₂₃ : d₂ < d₃) (hd₃ : d₃ = n - 1) :
    complementarySecondZagrebIndex
          (splitCliqueIndepJoin n (#(degreeFiber G d₂) + #(degreeFiber G d₃))) -
        complementarySecondZagrebIndex G =
      (#(degreeFiber G d₁) : ℝ) *
          ((#(degreeFiber G d₂) : ℝ) + (#(degreeFiber G d₃) : ℝ)) *
          ((d₁ : ℝ) ^ 2 - ((#(degreeFiber G d₂) : ℝ) + (#(degreeFiber G d₃) : ℝ)) ^ 2) +
        ((#(degreeFiber G d₁) : ℝ) * (#(degreeFiber G d₂) : ℝ) -
            (interFiberEdgeCount G d₁ d₂ : ℝ)) *
          (((n - 1 : ℕ) : ℝ) ^ 2 - (d₁ : ℝ) ^ 2) +
        ((interFiberEdgeCount G d₁ d₂ : ℝ) -
            (#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₂) : ℝ)) *
          (((n - 1 : ℕ) : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) := by
  rcases tridegreed_degreeFiber_bounds hcard hdeg_set hd₁₂ hd₂₃ hd₃ with
    ⟨_, _, _, hsum, _, _, _, _, _, _, _, _⟩
  let s : ℕ := #(degreeFiber G d₂) + #(degreeFiber G d₃)
  have hs_le_n : s ≤ n := by dsimp [s]; omega
  have hsub_cast : ((n - s : ℕ) : ℝ) = (#(degreeFiber G d₁) : ℝ) := by
    have hnat : n - s = #(degreeFiber G d₁) := by dsimp [s]; omega
    rw [hnat]
  change complementarySecondZagrebIndex (splitCliqueIndepJoin n s) -
      complementarySecondZagrebIndex G = _
  rw [complementarySecondZagrebIndex_splitCliqueIndepJoin hs_le_n, hsub_cast,
    complementarySecondZagrebIndex_eq_of_degreeFinset_triple_maxDegree hcard hdeg_set hd₁₂ hd₂₃
      hd₃]
  dsimp [s]
  push_cast
  ring

private lemma splitJoin_sub_cm2_case22 {G : SimpleGraph V} [DecidableRel G.Adj] {n d₁ d₂ d₃ : ℕ}
    (hcard : Fintype.card V = n) (hdeg_set : G.degreeFinset = {d₁, d₂, d₃})
    (hd₁₂ : d₁ < d₂) (hd₂₃ : d₂ < d₃) (hd₃ : d₃ = n - 1) :
    complementarySecondZagrebIndex (splitCliqueIndepJoin n d₁) -
        complementarySecondZagrebIndex G =
      (((#(degreeFiber G d₂) : ℝ) + (#(degreeFiber G d₃) : ℝ)) - (d₁ : ℝ)) * (d₁ : ℝ) *
          (((n - 1 : ℕ) : ℝ) ^ 2 - (d₁ : ℝ) ^ 2) +
        ((#(degreeFiber G d₁) : ℝ) * ((d₁ : ℝ) - (#(degreeFiber G d₃) : ℝ)) -
            (interFiberEdgeCount G d₁ d₂ : ℝ)) *
          (((n - 1 : ℕ) : ℝ) ^ 2 - (d₁ : ℝ) ^ 2) +
        ((interFiberEdgeCount G d₁ d₂ : ℝ) -
            (#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₂) : ℝ)) *
          (((n - 1 : ℕ) : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) := by
  rcases tridegreed_degreeFiber_bounds hcard hdeg_set hd₁₂ hd₂₃ hd₃ with
    ⟨_, _, _, hsum, _, _, hd₁_le, _, _, _, _, _⟩
  have hd₁_le_n : d₁ ≤ n := by omega
  have hsub_cast : ((n - d₁ : ℕ) : ℝ) =
      (#(degreeFiber G d₁) : ℝ) + (#(degreeFiber G d₂) : ℝ) + (#(degreeFiber G d₃) : ℝ) -
        (d₁ : ℝ) := by
    rw [Nat.cast_sub hd₁_le_n, ← hsum, Nat.cast_add, Nat.cast_add]
  rw [complementarySecondZagrebIndex_splitCliqueIndepJoin hd₁_le_n, hsub_cast,
    complementarySecondZagrebIndex_eq_of_degreeFinset_triple_maxDegree hcard hdeg_set hd₁₂ hd₂₃
      hd₃]
  ring

/-- When $a_{1,2} < \nu_3 \nu_2$, a tridegreed `n`-order graph `G` with degree finset
`{d₁, d₂, n - 1}` satisfies $cM_2(G) < \nu_3 (\nu_1 + \nu_2) ((n - 1)^2 - d_1^2)$ and
$cM_2(G) < cM_2(K_{\nu_3} + \overline{K}_{n - \nu_3})$. -/
theorem complementarySecondZagrebIndex_lt_of_interFiberEdgeCount_lt {G : SimpleGraph V}
    [DecidableRel G.Adj] {n d₁ d₂ d₃ : ℕ} (hcard : Fintype.card V = n)
    (hdeg_set : G.degreeFinset = {d₁, d₂, d₃}) (hd₁₂ : d₁ < d₂) (hd₂₃ : d₂ < d₃)
    (hd₃ : d₃ = n - 1)
    (hlt : interFiberEdgeCount G d₁ d₂ < #(degreeFiber G d₃) * #(degreeFiber G d₂)) :
    complementarySecondZagrebIndex G <
        (#(degreeFiber G d₃) : ℝ) * ((#(degreeFiber G d₁) : ℝ) + (#(degreeFiber G d₂) : ℝ)) *
          (((n - 1 : ℕ) : ℝ) ^ 2 - (d₁ : ℝ) ^ 2) ∧
      complementarySecondZagrebIndex G <
        complementarySecondZagrebIndex (splitCliqueIndepJoin n #(degreeFiber G d₃)) := by
  rcases tridegreed_degreeFiber_bounds hcard hdeg_set hd₁₂ hd₂₃ hd₃ with
    ⟨hν₁, hν₂, hν₃, _, _, hν₃_le_d₁, _, _, _, _, _, _⟩
  have hlt_r : (interFiberEdgeCount G d₁ d₂ : ℝ) <
      (#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₂) : ℝ) := by exact_mod_cast hlt
  have hd₁₂_sq : 0 < (d₂ : ℝ) ^ 2 - (d₁ : ℝ) ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ (Nat.cast_lt.mpr hd₁₂) (Nat.cast_nonneg d₁) (by decide))
  have hd₁_ν₃_sq : 0 ≤ (d₁ : ℝ) ^ 2 - (#(degreeFiber G d₃) : ℝ) ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hν₃_le_d₁) 2)
  have hcoeff_nonneg :
      0 ≤ (#(degreeFiber G d₃) : ℝ) * ((#(degreeFiber G d₁) : ℝ) + (#(degreeFiber G d₂) : ℝ)) :=
    by positivity
  have hfirst : complementarySecondZagrebIndex G <
      (#(degreeFiber G d₃) : ℝ) * ((#(degreeFiber G d₁) : ℝ) + (#(degreeFiber G d₂) : ℝ)) *
        (((n - 1 : ℕ) : ℝ) ^ 2 - (d₁ : ℝ) ^ 2) := by
    rw [complementarySecondZagrebIndex_eq_of_degreeFinset_triple_maxDegree hcard hdeg_set hd₁₂ hd₂₃
      hd₃]
    have hstep := weighted_sq_diff_triple_lt_of_ne (Nat.cast_nonneg d₁) (Nat.cast_lt.mpr hd₁₂)
      (Nat.cast_lt.mpr (hd₃ ▸ hd₂₃))
      ((#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₁) : ℝ)) (ne_of_gt hlt_r)
    rw [max_eq_left (le_of_lt hlt_r)] at hstep
    linarith
  have hsecond : complementarySecondZagrebIndex G <
      complementarySecondZagrebIndex (splitCliqueIndepJoin n #(degreeFiber G d₃)) := by
    have hid := splitJoin_sub_cm2_case1 hcard hdeg_set hd₁₂ hd₂₃ hd₃
    have ht1 : 0 ≤ (#(degreeFiber G d₃) : ℝ) *
        ((#(degreeFiber G d₁) : ℝ) + (#(degreeFiber G d₂) : ℝ)) *
        ((d₁ : ℝ) ^ 2 - (#(degreeFiber G d₃) : ℝ) ^ 2) := mul_nonneg hcoeff_nonneg hd₁_ν₃_sq
    have ht2 : 0 < ((#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₂) : ℝ) -
        (interFiberEdgeCount G d₁ d₂ : ℝ)) * ((d₂ : ℝ) ^ 2 - (d₁ : ℝ) ^ 2) :=
      mul_pos (sub_pos.mpr hlt_r) hd₁₂_sq
    linarith
  exact ⟨hfirst, hsecond⟩

/-- When $\nu_3 \nu_2 \le a_{1,2}$, a tridegreed `n`-order graph `G` with degree finset
`{d₁, d₂, n - 1}` satisfies $cM_2(G) \le (a_{1,2} + \nu_3 \nu_1) ((n - 1)^2 - d_1^2)$. -/
theorem complementarySecondZagrebIndex_le_of_mul_le_interFiberEdgeCount {G : SimpleGraph V}
    [DecidableRel G.Adj] {n d₁ d₂ d₃ : ℕ} (hcard : Fintype.card V = n)
    (hdeg_set : G.degreeFinset = {d₁, d₂, d₃}) (hd₁₂ : d₁ < d₂) (hd₂₃ : d₂ < d₃)
    (hd₃ : d₃ = n - 1)
    (hle : #(degreeFiber G d₃) * #(degreeFiber G d₂) ≤ interFiberEdgeCount G d₁ d₂) :
    complementarySecondZagrebIndex G ≤
      ((interFiberEdgeCount G d₁ d₂ : ℝ) +
          (#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₁) : ℝ)) *
        (((n - 1 : ℕ) : ℝ) ^ 2 - (d₁ : ℝ) ^ 2) := by
  have hle_r : (#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₂) : ℝ) ≤
      (interFiberEdgeCount G d₁ d₂ : ℝ) := by exact_mod_cast hle
  rw [complementarySecondZagrebIndex_eq_of_degreeFinset_triple_maxDegree hcard hdeg_set hd₁₂ hd₂₃
    hd₃]
  have hstep := weighted_sq_diff_triple_le (Nat.cast_nonneg d₁)
    (Nat.cast_le.mpr (le_of_lt hd₁₂)) (Nat.cast_le.mpr (le_of_lt (hd₃ ▸ hd₂₃)))
    ((#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₂) : ℝ))
    ((#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₁) : ℝ))
    (interFiberEdgeCount G d₁ d₂ : ℝ)
  rw [max_eq_right hle_r] at hstep
  linarith

/-- When $\nu_3 \nu_2 \le a_{1,2}$, $\nu_2 + \nu_3 \le d_1$, and at least one of the three
inequalities $\nu_3 \nu_2 \le a_{1,2}$, $\nu_2 + \nu_3 \le d_1$, $a_{1,2} \le \nu_1 \nu_2$ is
strict, $cM_2(G) < cM_2(K_{\nu_2 + \nu_3} + \overline{K}_{n - \nu_2 - \nu_3})$. -/
theorem complementarySecondZagrebIndex_lt_splitCliqueIndepJoin_of_case21_strict {G : SimpleGraph V}
    [DecidableRel G.Adj] {n d₁ d₂ d₃ : ℕ} (hcard : Fintype.card V = n)
    (hdeg_set : G.degreeFinset = {d₁, d₂, d₃}) (hd₁₂ : d₁ < d₂) (hd₂₃ : d₂ < d₃)
    (hd₃ : d₃ = n - 1)
    (hle : #(degreeFiber G d₃) * #(degreeFiber G d₂) ≤ interFiberEdgeCount G d₁ d₂)
    (hs_le : #(degreeFiber G d₂) + #(degreeFiber G d₃) ≤ d₁)
    (hstrict : ¬ (#(degreeFiber G d₃) * #(degreeFiber G d₂) = interFiberEdgeCount G d₁ d₂ ∧
      #(degreeFiber G d₂) + #(degreeFiber G d₃) = d₁ ∧
      interFiberEdgeCount G d₁ d₂ = #(degreeFiber G d₁) * #(degreeFiber G d₂))) :
    complementarySecondZagrebIndex G <
      complementarySecondZagrebIndex
        (splitCliqueIndepJoin n (#(degreeFiber G d₂) + #(degreeFiber G d₃))) := by
  rcases tridegreed_degreeFiber_bounds hcard hdeg_set hd₁₂ hd₂₃ hd₃ with
    ⟨hν₁, hν₂, hν₃, _, _, _, _, _, ha₁₂_mul, _, _, _⟩
  have hid := splitJoin_sub_cm2_case21 hcard hdeg_set hd₁₂ hd₂₃ hd₃
  have hν₁_pos : (0 : ℝ) < (#(degreeFiber G d₁) : ℝ) := by exact_mod_cast hν₁
  have hs_pos : (0 : ℝ) < (#(degreeFiber G d₂) : ℝ) + (#(degreeFiber G d₃) : ℝ) := by
    have : 0 < #(degreeFiber G d₂) + #(degreeFiber G d₃) := by omega
    exact_mod_cast this
  have hd₁_lt_n1 : (d₁ : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (hd₃ ▸ (hd₁₂.trans hd₂₃))
  have hd₂_lt_n1 : (d₂ : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (hd₃ ▸ hd₂₃)
  have hsq₁ : 0 < ((n - 1 : ℕ) : ℝ) ^ 2 - (d₁ : ℝ) ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ hd₁_lt_n1 (Nat.cast_nonneg d₁) (by decide))
  have hsq₂ : 0 < ((n - 1 : ℕ) : ℝ) ^ 2 - (d₂ : ℝ) ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ hd₂_lt_n1 (Nat.cast_nonneg d₂) (by decide))
  have hs_le_r : (#(degreeFiber G d₂) : ℝ) + (#(degreeFiber G d₃) : ℝ) ≤ (d₁ : ℝ) := by
    exact_mod_cast hs_le
  have hsq_s : 0 ≤ (d₁ : ℝ) ^ 2 - ((#(degreeFiber G d₂) : ℝ) + (#(degreeFiber G d₃) : ℝ)) ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (le_of_lt hs_pos) hs_le_r 2)
  have hle_r : (#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₂) : ℝ) ≤
      (interFiberEdgeCount G d₁ d₂ : ℝ) := by exact_mod_cast hle
  have hmul_r : (interFiberEdgeCount G d₁ d₂ : ℝ) ≤
      (#(degreeFiber G d₁) : ℝ) * (#(degreeFiber G d₂) : ℝ) := by exact_mod_cast ha₁₂_mul
  have ht1 : 0 ≤ (#(degreeFiber G d₁) : ℝ) *
      ((#(degreeFiber G d₂) : ℝ) + (#(degreeFiber G d₃) : ℝ)) *
      ((d₁ : ℝ) ^ 2 - ((#(degreeFiber G d₂) : ℝ) + (#(degreeFiber G d₃) : ℝ)) ^ 2) :=
    mul_nonneg (mul_nonneg (le_of_lt hν₁_pos) (le_of_lt hs_pos)) hsq_s
  have ht2 : 0 ≤ ((#(degreeFiber G d₁) : ℝ) * (#(degreeFiber G d₂) : ℝ) -
      (interFiberEdgeCount G d₁ d₂ : ℝ)) * (((n - 1 : ℕ) : ℝ) ^ 2 - (d₁ : ℝ) ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hmul_r) (le_of_lt hsq₁)
  have ht3 : 0 ≤ ((interFiberEdgeCount G d₁ d₂ : ℝ) -
      (#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₂) : ℝ)) *
      (((n - 1 : ℕ) : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hle_r) (le_of_lt hsq₂)
  by_contra hge
  push Not at hge
  have ht1_eq : (#(degreeFiber G d₁) : ℝ) *
      ((#(degreeFiber G d₂) : ℝ) + (#(degreeFiber G d₃) : ℝ)) *
      ((d₁ : ℝ) ^ 2 - ((#(degreeFiber G d₂) : ℝ) + (#(degreeFiber G d₃) : ℝ)) ^ 2) = 0 := by
    linarith
  have ht2_eq : ((#(degreeFiber G d₁) : ℝ) * (#(degreeFiber G d₂) : ℝ) -
      (interFiberEdgeCount G d₁ d₂ : ℝ)) * (((n - 1 : ℕ) : ℝ) ^ 2 - (d₁ : ℝ) ^ 2) = 0 := by
    linarith
  have ht3_eq : ((interFiberEdgeCount G d₁ d₂ : ℝ) -
      (#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₂) : ℝ)) *
      (((n - 1 : ℕ) : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) = 0 := by
    linarith
  have hzero1 : (d₁ : ℝ) ^ 2 - ((#(degreeFiber G d₂) : ℝ) + (#(degreeFiber G d₃) : ℝ)) ^ 2 = 0 :=
    (mul_eq_zero.mp ht1_eq).resolve_left (ne_of_gt (mul_pos hν₁_pos hs_pos))
  have hzero2 : (#(degreeFiber G d₁) : ℝ) * (#(degreeFiber G d₂) : ℝ) -
      (interFiberEdgeCount G d₁ d₂ : ℝ) = 0 :=
    (mul_eq_zero.mp ht2_eq).resolve_right (ne_of_gt hsq₁)
  have hzero3 : (interFiberEdgeCount G d₁ d₂ : ℝ) -
      (#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₂) : ℝ) = 0 :=
    (mul_eq_zero.mp ht3_eq).resolve_right (ne_of_gt hsq₂)
  have heq_s_sq : (#(degreeFiber G d₂) + #(degreeFiber G d₃)) ^ 2 = d₁ ^ 2 := by
    exact_mod_cast (sub_eq_zero.mp hzero1).symm
  have heq_s : #(degreeFiber G d₂) + #(degreeFiber G d₃) = d₁ :=
    (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp heq_s_sq
  have heq₁ : #(degreeFiber G d₃) * #(degreeFiber G d₂) = interFiberEdgeCount G d₁ d₂ := by
    exact_mod_cast (sub_eq_zero.mp hzero3).symm
  have heq₃ : interFiberEdgeCount G d₁ d₂ = #(degreeFiber G d₁) * #(degreeFiber G d₂) := by
    exact_mod_cast (sub_eq_zero.mp hzero2).symm
  exact hstrict ⟨heq₁, heq_s, heq₃⟩

/-- When $\nu_3 \nu_2 = a_{1,2}$, $\nu_2 + \nu_3 = d_1$, and $a_{1,2} = \nu_1 \nu_2$, one has
$\nu_1 = \nu_3$, $n / 2 < \nu_2 + \nu_3$, and
$cM_2(G) = cM_2(K_{\nu_2 + \nu_3} + \overline{K}_{n - \nu_2 - \nu_3})$. -/
theorem complementarySecondZagrebIndex_eq_splitCliqueIndepJoin_of_case21_eq {G : SimpleGraph V}
    [DecidableRel G.Adj] {n d₁ d₂ d₃ : ℕ} (hcard : Fintype.card V = n)
    (hdeg_set : G.degreeFinset = {d₁, d₂, d₃}) (hd₁₂ : d₁ < d₂) (hd₂₃ : d₂ < d₃)
    (hd₃ : d₃ = n - 1)
    (heq₁ : #(degreeFiber G d₃) * #(degreeFiber G d₂) = interFiberEdgeCount G d₁ d₂)
    (heq₂ : #(degreeFiber G d₂) + #(degreeFiber G d₃) = d₁)
    (heq₃ : interFiberEdgeCount G d₁ d₂ = #(degreeFiber G d₁) * #(degreeFiber G d₂)) :
    #(degreeFiber G d₁) = #(degreeFiber G d₃) ∧
      n / 2 < #(degreeFiber G d₂) + #(degreeFiber G d₃) ∧
      complementarySecondZagrebIndex G =
        complementarySecondZagrebIndex
          (splitCliqueIndepJoin n (#(degreeFiber G d₂) + #(degreeFiber G d₃))) := by
  rcases tridegreed_degreeFiber_bounds hcard hdeg_set hd₁₂ hd₂₃ hd₃ with
    ⟨_, hν₂, _, hsum, _, _, _, _, _, _, _, _⟩
  have hν₁₃ : #(degreeFiber G d₁) = #(degreeFiber G d₃) :=
    Nat.eq_of_mul_eq_mul_right hν₂ (heq₃.symm.trans heq₁.symm)
  have hhalf : n / 2 < #(degreeFiber G d₂) + #(degreeFiber G d₃) := by omega
  have hid := splitJoin_sub_cm2_case21 hcard hdeg_set hd₁₂ hd₂₃ hd₃
  have heq₂_r : (#(degreeFiber G d₂) : ℝ) + (#(degreeFiber G d₃) : ℝ) = (d₁ : ℝ) := by
    exact_mod_cast heq₂
  have heq₃_r : (interFiberEdgeCount G d₁ d₂ : ℝ) =
      (#(degreeFiber G d₁) : ℝ) * (#(degreeFiber G d₂) : ℝ) := by exact_mod_cast heq₃
  rw [heq₂_r, heq₃_r, hν₁₃] at hid
  exact ⟨hν₁₃, hhalf, by linarith⟩

/-- When $\nu_3 \nu_2 \le a_{1,2}$ and $d_1 < \nu_2 + \nu_3$, a tridegreed `n`-order graph `G` with
degree finset `{d₁, d₂, n - 1}` satisfies
$cM_2(G) < cM_2(K_{d_1} + \overline{K}_{n - d_1})$. -/
theorem complementarySecondZagrebIndex_lt_splitCliqueIndepJoin_of_lt_add_degreeFiber
    {G : SimpleGraph V} [DecidableRel G.Adj] {n d₁ d₂ d₃ : ℕ} (hcard : Fintype.card V = n)
    (hdeg_set : G.degreeFinset = {d₁, d₂, d₃}) (hd₁₂ : d₁ < d₂) (hd₂₃ : d₂ < d₃)
    (hd₃ : d₃ = n - 1)
    (hle : #(degreeFiber G d₃) * #(degreeFiber G d₂) ≤ interFiberEdgeCount G d₁ d₂)
    (hd₁_lt_s : d₁ < #(degreeFiber G d₂) + #(degreeFiber G d₃)) :
    complementarySecondZagrebIndex G <
      complementarySecondZagrebIndex (splitCliqueIndepJoin n d₁) := by
  rcases tridegreed_degreeFiber_bounds hcard hdeg_set hd₁₂ hd₂₃ hd₃ with
    ⟨_, _, hν₃, _, _, hν₃_le_d₁, _, _, _, ha₁₂_sub, _, _⟩
  have hid := splitJoin_sub_cm2_case22 hcard hdeg_set hd₁₂ hd₂₃ hd₃
  have hdiff_pos : 0 < ((#(degreeFiber G d₂) : ℝ) + (#(degreeFiber G d₃) : ℝ)) - (d₁ : ℝ) := by
    have : (d₁ : ℝ) < (#(degreeFiber G d₂) : ℝ) + (#(degreeFiber G d₃) : ℝ) := by
      exact_mod_cast hd₁_lt_s
    linarith
  have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := by
    have : 0 < d₁ := by omega
    exact_mod_cast this
  have hd₁_lt_n1 : (d₁ : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (hd₃ ▸ (hd₁₂.trans hd₂₃))
  have hd₂_lt_n1 : (d₂ : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (hd₃ ▸ hd₂₃)
  have hsq₁ : 0 < ((n - 1 : ℕ) : ℝ) ^ 2 - (d₁ : ℝ) ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ hd₁_lt_n1 (Nat.cast_nonneg d₁) (by decide))
  have hsq₂ : 0 < ((n - 1 : ℕ) : ℝ) ^ 2 - (d₂ : ℝ) ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ hd₂_lt_n1 (Nat.cast_nonneg d₂) (by decide))
  have ha_sub_r : (interFiberEdgeCount G d₁ d₂ : ℝ) ≤
      (#(degreeFiber G d₁) : ℝ) * ((d₁ : ℝ) - (#(degreeFiber G d₃) : ℝ)) := by
    have hcast : (((#(degreeFiber G d₁) * (d₁ - #(degreeFiber G d₃)) : ℕ) : ℝ)) =
        (#(degreeFiber G d₁) : ℝ) * ((d₁ : ℝ) - (#(degreeFiber G d₃) : ℝ)) := by
      push_cast [hν₃_le_d₁]
      rfl
    rw [← hcast]
    exact_mod_cast ha₁₂_sub
  have hle_r : (#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₂) : ℝ) ≤
      (interFiberEdgeCount G d₁ d₂ : ℝ) := by exact_mod_cast hle
  have ht1 : 0 < (((#(degreeFiber G d₂) : ℝ) + (#(degreeFiber G d₃) : ℝ)) - (d₁ : ℝ)) * (d₁ : ℝ) *
      (((n - 1 : ℕ) : ℝ) ^ 2 - (d₁ : ℝ) ^ 2) :=
    mul_pos (mul_pos hdiff_pos hd₁_pos) hsq₁
  have ht2 : 0 ≤ ((#(degreeFiber G d₁) : ℝ) * ((d₁ : ℝ) - (#(degreeFiber G d₃) : ℝ)) -
      (interFiberEdgeCount G d₁ d₂ : ℝ)) * (((n - 1 : ℕ) : ℝ) ^ 2 - (d₁ : ℝ) ^ 2) :=
    mul_nonneg (sub_nonneg.mpr ha_sub_r) (le_of_lt hsq₁)
  have ht3 : 0 ≤ ((interFiberEdgeCount G d₁ d₂ : ℝ) -
      (#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₂) : ℝ)) *
      (((n - 1 : ℕ) : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hle_r) (le_of_lt hsq₂)
  linarith

private lemma boundary_multiples_of_five_pred_gap {n : ℕ}
    (hmem : n ∈ ({15, 20, 25, 30} : Finset ℕ)) :
    (3 / 10 : ℝ) * (n : ℝ) < ((2 * n / 5 - 1 : ℕ) : ℝ) ∧
      ((2 * n / 5 - 1 : ℕ) : ℝ) < (4 / 10 : ℝ) * (n : ℝ) ∧
      complementarySecondZagrebIndex (splitCliqueIndepJoin n (2 * n / 5)) ≤
        complementarySecondZagrebIndex (splitCliqueIndepJoin n (2 * n / 5 - 1)) + 120 := by
  have hfin : ∀ m ∈ ({15, 20, 25, 30} : Finset ℕ),
      3 * m < 10 * (2 * m / 5 - 1) ∧ 10 * (2 * m / 5 - 1) < 4 * m ∧
        2 * m / 5 ≤ m ∧ 2 * m / 5 - 1 ≤ m ∧
        (2 * m / 5) * (m - 2 * m / 5) * ((m - 1) ^ 2 - (2 * m / 5) ^ 2) ≤
          (2 * m / 5 - 1) * (m - (2 * m / 5 - 1)) * ((m - 1) ^ 2 - (2 * m / 5 - 1) ^ 2) +
            120 := by decide
  rcases hfin n hmem with ⟨hlo, hhi, hs_le, ht_le, hgap⟩
  have hlo_r : 3 * (n : ℝ) < 10 * ((2 * n / 5 - 1 : ℕ) : ℝ) := by exact_mod_cast hlo
  have hhi_r : 10 * ((2 * n / 5 - 1 : ℕ) : ℝ) < 4 * (n : ℝ) := by exact_mod_cast hhi
  refine ⟨by linarith, by linarith, ?_⟩
  rw [← cast_complementarySecondZagrebIndexNat, ← cast_complementarySecondZagrebIndexNat,
    complementarySecondZagrebIndexNat_splitCliqueIndepJoin hs_le,
    complementarySecondZagrebIndexNat_splitCliqueIndepJoin ht_le]
  exact_mod_cast hgap

private lemma exists_lt_splitCliqueIndepJoin_of_lt_and_gap {G : SimpleGraph V} [DecidableRel G.Adj]
    {n s : ℕ} (hn : 11 ≤ n) (hs1 : 1 ≤ s) (hs2 : s ≤ n - 2)
    (hlt : complementarySecondZagrebIndex G <
      complementarySecondZagrebIndex (splitCliqueIndepJoin n s))
    (hgap : 15 ≤ n → 5 * s = 2 * n →
      complementarySecondZagrebIndex G + 156 ≤
        complementarySecondZagrebIndex (splitCliqueIndepJoin n s)) :
    ∃ t : ℕ, (3 / 10 : ℝ) * (n : ℝ) < (t : ℝ) ∧ (t : ℝ) < (4 / 10 : ℝ) * (n : ℝ) ∧
      complementarySecondZagrebIndex G <
        complementarySecondZagrebIndex (splitCliqueIndepJoin n t) := by
  by_cases hbd : n ∈ ({15, 20, 25, 30} : Finset ℕ) ∧ 5 * s = 2 * n
  · rcases hbd with ⟨hmem, h5s⟩
    have hn15 : 15 ≤ n := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega
    have hs_eq : s = 2 * n / 5 := by omega
    have h156 := hgap hn15 h5s
    rw [hs_eq] at h156
    rcases boundary_multiples_of_five_pred_gap hmem with ⟨hlo, hhi, h120⟩
    exact ⟨2 * n / 5 - 1, hlo, hhi, by linarith⟩
  · have hcond : n ∉ ({15, 20, 25, 30} : Finset ℕ) ∨ 5 * s ≠ 2 * n := by tauto
    obtain ⟨t, hlo, hhi, hle⟩ :=
      exists_strict_three_tenths_four_tenths_splitCliqueIndepJoin_ge_of_ne hn hs1 hs2 hcond
    exact ⟨t, hlo, hhi, hlt.trans_le hle⟩

private lemma thirteen_le_sq_sub_sq {a b : ℝ} (ha : 6 ≤ a) (hab : a + 1 ≤ b) :
    13 ≤ b ^ 2 - a ^ 2 := by
  have h1 : 1 ≤ b - a := by linarith
  have h2 : 13 ≤ b + a := by linarith
  have hmul : (1 : ℝ) * 13 ≤ (b - a) * (b + a) := mul_le_mul h1 h2 (by norm_num) (by linarith)
  have hid : (b - a) * (b + a) = b ^ 2 - a ^ 2 := by ring
  linarith

private lemma twenty_seven_le_sq_sub_sq {a b : ℝ} (ha0 : 0 ≤ a) (hb : 14 ≤ b) (hab : a + 1 ≤ b) :
    27 ≤ b ^ 2 - a ^ 2 := by
  have hdiff : 0 ≤ (b - 1 - a) * (b - 1 + a) := mul_nonneg (by linarith) (by linarith)
  have hid : b ^ 2 - a ^ 2 - (2 * b - 1) = (b - 1 - a) * (b - 1 + a) := by ring
  linarith

private lemma two_fifths_sq_gap {n s : ℕ} (hn15 : 15 ≤ n) (h5s : 5 * s = 2 * n) :
    6 ≤ s ∧ 9 ≤ n - s ∧ 160 ≤ ((n - 1 : ℕ) : ℝ) ^ 2 - (s : ℝ) ^ 2 := by
  have hs6 : 6 ≤ s := by omega
  have hns9 : 9 ≤ n - s := by omega
  have hdiff_r : (8 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) - (s : ℝ) := by
    have : (s : ℝ) + 8 ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : s + 8 ≤ n - 1)
    linarith
  have hsum_r : (20 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) + (s : ℝ) := by
    exact_mod_cast (by omega : 20 ≤ (n - 1) + s)
  have hmul : (8 : ℝ) * 20 ≤ (((n - 1 : ℕ) : ℝ) - (s : ℝ)) * (((n - 1 : ℕ) : ℝ) + (s : ℝ)) :=
    mul_le_mul hdiff_r hsum_r (by norm_num) (by linarith)
  have hid : (((n - 1 : ℕ) : ℝ) - (s : ℝ)) * (((n - 1 : ℕ) : ℝ) + (s : ℝ)) =
      ((n - 1 : ℕ) : ℝ) ^ 2 - (s : ℝ) ^ 2 := by ring
  exact ⟨hs6, hns9, by linarith⟩

private lemma gap_case1 {G : SimpleGraph V} [DecidableRel G.Adj] {n d₁ d₂ d₃ : ℕ}
    (hcard : Fintype.card V = n) (hdeg_set : G.degreeFinset = {d₁, d₂, d₃})
    (hd₁₂ : d₁ < d₂) (hd₂₃ : d₂ < d₃) (hd₃ : d₃ = n - 1)
    (hlt : interFiberEdgeCount G d₁ d₂ < #(degreeFiber G d₃) * #(degreeFiber G d₂))
    (hn15 : 15 ≤ n) (h5s : 5 * #(degreeFiber G d₃) = 2 * n) :
    complementarySecondZagrebIndex G + 156 ≤
      complementarySecondZagrebIndex (splitCliqueIndepJoin n #(degreeFiber G d₃)) := by
  rcases tridegreed_degreeFiber_bounds hcard hdeg_set hd₁₂ hd₂₃ hd₃ with
    ⟨_, _, _, hsum, _, hν₃_le_d₁, _, _, _, ha₁₂_sub, _, _⟩
  rcases two_fifths_sq_gap hn15 h5s with ⟨hs6, hns9, _⟩
  have hid := splitJoin_sub_cm2_case1 hcard hdeg_set hd₁₂ hd₂₃ hd₃
  have hlt_r : (interFiberEdgeCount G d₁ d₂ : ℝ) <
      (#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₂) : ℝ) := by exact_mod_cast hlt
  have hd₁₂_sq : 0 ≤ (d₂ : ℝ) ^ 2 - (d₁ : ℝ) ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg d₁) (Nat.cast_le.mpr (le_of_lt hd₁₂)) 2)
  rcases eq_or_lt_of_le hν₃_le_d₁ with heq_d₁ | hlt_d₁
  · have hsub0 : d₁ - #(degreeFiber G d₃) = 0 := by omega
    have ha₀ : interFiberEdgeCount G d₁ d₂ = 0 := by rw [hsub0, Nat.mul_zero] at ha₁₂_sub; omega
    have hν₂_ge2 : 2 ≤ #(degreeFiber G d₂) :=
      two_le_card_degreeFiber_two_of_interFiberEdgeCount_eq_zero hcard hdeg_set hd₁₂ hd₂₃ hd₃ ha₀
    have hprod_ge : (12 : ℝ) ≤ (#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₂) : ℝ) := by
      have : 12 ≤ #(degreeFiber G d₃) * #(degreeFiber G d₂) := Nat.mul_le_mul hs6 hν₂_ge2
      exact_mod_cast this
    have hd₂_ge : (#(degreeFiber G d₃) : ℝ) + 1 ≤ (d₂ : ℝ) := by
      exact_mod_cast (by omega : #(degreeFiber G d₃) + 1 ≤ d₂)
    have hν₃_ge6 : (6 : ℝ) ≤ (#(degreeFiber G d₃) : ℝ) := by exact_mod_cast hs6
    have hd₁_eq_r : (d₁ : ℝ) = (#(degreeFiber G d₃) : ℝ) := by exact_mod_cast heq_d₁.symm
    have hsq_ge13 : (13 : ℝ) ≤ (d₂ : ℝ) ^ 2 - (d₁ : ℝ) ^ 2 := by
      rw [hd₁_eq_r]
      exact thirteen_le_sq_sub_sq hν₃_ge6 hd₂_ge
    have hmul156 : (12 : ℝ) * 13 ≤
        ((#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₂) : ℝ) - 0) *
          ((d₂ : ℝ) ^ 2 - (d₁ : ℝ) ^ 2) := by
      rw [sub_zero]
      exact mul_le_mul hprod_ge hsq_ge13 (by norm_num) (by linarith)
    rw [ha₀, Nat.cast_zero, hd₁_eq_r, sub_self, mul_zero, zero_add] at hid
    rw [hd₁_eq_r] at hmul156
    linarith
  · have hprod_ge : (54 : ℝ) ≤
        (#(degreeFiber G d₃) : ℝ) * ((#(degreeFiber G d₁) : ℝ) + (#(degreeFiber G d₂) : ℝ)) := by
      have h12 : 9 ≤ #(degreeFiber G d₁) + #(degreeFiber G d₂) := by omega
      have : 54 ≤ #(degreeFiber G d₃) * (#(degreeFiber G d₁) + #(degreeFiber G d₂)) :=
        Nat.mul_le_mul hs6 h12
      exact_mod_cast this
    have hd₁_ge : (#(degreeFiber G d₃) : ℝ) + 1 ≤ (d₁ : ℝ) := by exact_mod_cast hlt_d₁
    have hν₃_ge6 : (6 : ℝ) ≤ (#(degreeFiber G d₃) : ℝ) := by exact_mod_cast hs6
    have hsq_ge13 : (13 : ℝ) ≤ (d₁ : ℝ) ^ 2 - (#(degreeFiber G d₃) : ℝ) ^ 2 :=
      thirteen_le_sq_sub_sq hν₃_ge6 hd₁_ge
    have ht1 : (54 : ℝ) * 13 ≤
        (#(degreeFiber G d₃) : ℝ) * ((#(degreeFiber G d₁) : ℝ) + (#(degreeFiber G d₂) : ℝ)) *
          ((d₁ : ℝ) ^ 2 - (#(degreeFiber G d₃) : ℝ) ^ 2) :=
      mul_le_mul hprod_ge hsq_ge13 (by norm_num) (by linarith)
    have ht2 : 0 ≤ ((#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₂) : ℝ) -
        (interFiberEdgeCount G d₁ d₂ : ℝ)) * ((d₂ : ℝ) ^ 2 - (d₁ : ℝ) ^ 2) :=
      mul_nonneg (sub_nonneg.mpr (le_of_lt hlt_r)) hd₁₂_sq
    linarith

private lemma gap_case21 {G : SimpleGraph V} [DecidableRel G.Adj] {n d₁ d₂ d₃ : ℕ}
    (hcard : Fintype.card V = n) (hdeg_set : G.degreeFinset = {d₁, d₂, d₃})
    (hd₁₂ : d₁ < d₂) (hd₂₃ : d₂ < d₃) (hd₃ : d₃ = n - 1)
    (hle : #(degreeFiber G d₃) * #(degreeFiber G d₂) ≤ interFiberEdgeCount G d₁ d₂)
    (hs_le : #(degreeFiber G d₂) + #(degreeFiber G d₃) ≤ d₁)
    (hn15 : 15 ≤ n) (h5s : 5 * (#(degreeFiber G d₂) + #(degreeFiber G d₃)) = 2 * n) :
    complementarySecondZagrebIndex G + 156 ≤
      complementarySecondZagrebIndex
        (splitCliqueIndepJoin n (#(degreeFiber G d₂) + #(degreeFiber G d₃))) := by
  rcases tridegreed_degreeFiber_bounds hcard hdeg_set hd₁₂ hd₂₃ hd₃ with
    ⟨_, _, _, hsum, _, _, _, hd₂_le, ha₁₂_mul, _, _, _⟩
  let s : ℕ := #(degreeFiber G d₂) + #(degreeFiber G d₃)
  rcases two_fifths_sq_gap hn15 h5s with ⟨hs6, hns9, hsq160⟩
  have hid := splitJoin_sub_cm2_case21 hcard hdeg_set hd₁₂ hd₂₃ hd₃
  have hν₁_eq : #(degreeFiber G d₁) = n - s := by dsimp [s]; omega
  have hle_r : (#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₂) : ℝ) ≤
      (interFiberEdgeCount G d₁ d₂ : ℝ) := by exact_mod_cast hle
  have hmul_r : (interFiberEdgeCount G d₁ d₂ : ℝ) ≤
      (#(degreeFiber G d₁) : ℝ) * (#(degreeFiber G d₂) : ℝ) := by exact_mod_cast ha₁₂_mul
  have hd₁_lt_n1 : (d₁ : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : d₁ ≤ n - 1)
  have hd₂_lt_n1 : (d₂ : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : d₂ ≤ n - 1)
  have hsq₁_nonneg : 0 ≤ ((n - 1 : ℕ) : ℝ) ^ 2 - (d₁ : ℝ) ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg d₁) hd₁_lt_n1 2)
  have hsq₂_nonneg : 0 ≤ ((n - 1 : ℕ) : ℝ) ^ 2 - (d₂ : ℝ) ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg d₂) hd₂_lt_n1 2)
  have ht2_nonneg : 0 ≤ ((#(degreeFiber G d₁) : ℝ) * (#(degreeFiber G d₂) : ℝ) -
      (interFiberEdgeCount G d₁ d₂ : ℝ)) * (((n - 1 : ℕ) : ℝ) ^ 2 - (d₁ : ℝ) ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hmul_r) hsq₁_nonneg
  have ht3_nonneg : 0 ≤ ((interFiberEdgeCount G d₁ d₂ : ℝ) -
      (#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₂) : ℝ)) *
      (((n - 1 : ℕ) : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hle_r) hsq₂_nonneg
  rcases eq_or_lt_of_le hs_le with hs_eq_d₁ | hs_lt_d₁
  · have hs_cast : ((#(degreeFiber G d₂) : ℝ) + (#(degreeFiber G d₃) : ℝ)) = (s : ℝ) := by
      dsimp [s]; push_cast; rfl
    have hd₁_eq_r : (d₁ : ℝ) = (s : ℝ) := by rw [← hs_cast]; exact_mod_cast hs_eq_d₁.symm
    rcases eq_or_lt_of_le ha₁₂_mul with ha_eq | ha_lt
    · have hν₂_ge2 : 2 ≤ #(degreeFiber G d₂) :=
        two_le_card_degreeFiber_two_of_interFiberEdgeCount_eq_mul hcard hdeg_set hd₁₂ hd₂₃ hd₃
          ha_eq
      have hdiff_ν : 5 ≤ #(degreeFiber G d₁) - #(degreeFiber G d₃) := by dsimp [s] at *; omega
      have hcoeff3 : (10 : ℝ) ≤ (interFiberEdgeCount G d₁ d₂ : ℝ) -
          (#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₂) : ℝ) := by
        have hnat : 10 ≤ #(degreeFiber G d₁) * #(degreeFiber G d₂) -
            #(degreeFiber G d₃) * #(degreeFiber G d₂) := by
          rw [← Nat.sub_mul]
          exact Nat.mul_le_mul hdiff_ν hν₂_ge2
        have hcast : (((#(degreeFiber G d₁) * #(degreeFiber G d₂) -
            #(degreeFiber G d₃) * #(degreeFiber G d₂) : ℕ) : ℝ)) =
            (interFiberEdgeCount G d₁ d₂ : ℝ) -
              (#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₂) : ℝ) := by
          rw [← ha_eq, Nat.cast_sub hle, Nat.cast_mul]
        rw [← hcast]
        exact_mod_cast hnat
      have hsq₂_ge27 : (27 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ 2 - (d₂ : ℝ) ^ 2 :=
        twenty_seven_le_sq_sub_sq (Nat.cast_nonneg d₂)
          (by exact_mod_cast (by omega : 14 ≤ n - 1))
          (by exact_mod_cast (by omega : d₂ + 1 ≤ n - 1))
      have ht3_ge : (10 : ℝ) * 27 ≤
          ((interFiberEdgeCount G d₁ d₂ : ℝ) -
              (#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₂) : ℝ)) *
            (((n - 1 : ℕ) : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) :=
        mul_le_mul hcoeff3 hsq₂_ge27 (by norm_num) (by linarith)
      rw [hs_cast, hd₁_eq_r, sub_self, mul_zero, zero_add] at hid
      rw [hd₁_eq_r] at ht2_nonneg
      linarith
    · have hcoeff2 : (1 : ℝ) ≤ (#(degreeFiber G d₁) : ℝ) * (#(degreeFiber G d₂) : ℝ) -
          (interFiberEdgeCount G d₁ d₂ : ℝ) := by
        have : (interFiberEdgeCount G d₁ d₂ : ℝ) + 1 ≤
            (#(degreeFiber G d₁) : ℝ) * (#(degreeFiber G d₂) : ℝ) := by exact_mod_cast ha_lt
        linarith
      have ht2_ge : (1 : ℝ) * 160 ≤
          ((#(degreeFiber G d₁) : ℝ) * (#(degreeFiber G d₂) : ℝ) -
              (interFiberEdgeCount G d₁ d₂ : ℝ)) *
            (((n - 1 : ℕ) : ℝ) ^ 2 - (s : ℝ) ^ 2) :=
        mul_le_mul hcoeff2 hsq160 (by norm_num) (by linarith)
      rw [hs_cast, hd₁_eq_r, sub_self, mul_zero, zero_add] at hid
      linarith
  · have hs_cast : ((#(degreeFiber G d₂) : ℝ) + (#(degreeFiber G d₃) : ℝ)) = (s : ℝ) := by
      dsimp [s]; push_cast; rfl
    have hprod_ge : (54 : ℝ) ≤ (#(degreeFiber G d₁) : ℝ) * (s : ℝ) := by
      have : 54 ≤ #(degreeFiber G d₁) * s := by rw [hν₁_eq]; exact Nat.mul_le_mul hns9 hs6
      exact_mod_cast this
    have hd₁_ge : (s : ℝ) + 1 ≤ (d₁ : ℝ) := by exact_mod_cast hs_lt_d₁
    have hs_ge6 : (6 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs6
    have hsq_ge13 : (13 : ℝ) ≤ (d₁ : ℝ) ^ 2 - (s : ℝ) ^ 2 := thirteen_le_sq_sub_sq hs_ge6 hd₁_ge
    have ht1_ge : (54 : ℝ) * 13 ≤
        (#(degreeFiber G d₁) : ℝ) * (s : ℝ) * ((d₁ : ℝ) ^ 2 - (s : ℝ) ^ 2) :=
      mul_le_mul hprod_ge hsq_ge13 (by norm_num) (by linarith)
    rw [hs_cast] at hid
    linarith

private lemma gap_case22 {G : SimpleGraph V} [DecidableRel G.Adj] {n d₁ d₂ d₃ : ℕ}
    (hcard : Fintype.card V = n) (hdeg_set : G.degreeFinset = {d₁, d₂, d₃})
    (hd₁₂ : d₁ < d₂) (hd₂₃ : d₂ < d₃) (hd₃ : d₃ = n - 1)
    (hle : #(degreeFiber G d₃) * #(degreeFiber G d₂) ≤ interFiberEdgeCount G d₁ d₂)
    (hd₁_lt_s : d₁ < #(degreeFiber G d₂) + #(degreeFiber G d₃))
    (hn15 : 15 ≤ n) (h5s : 5 * d₁ = 2 * n) :
    complementarySecondZagrebIndex G + 156 ≤
      complementarySecondZagrebIndex (splitCliqueIndepJoin n d₁) := by
  rcases tridegreed_degreeFiber_bounds hcard hdeg_set hd₁₂ hd₂₃ hd₃ with
    ⟨_, _, _, _, _, hν₃_le_d₁, _, _, _, ha₁₂_sub, _, _⟩
  rcases two_fifths_sq_gap hn15 h5s with ⟨hs6, _, hsq160⟩
  have hid := splitJoin_sub_cm2_case22 hcard hdeg_set hd₁₂ hd₂₃ hd₃
  have hdiff_ge1 : (1 : ℝ) ≤ ((#(degreeFiber G d₂) : ℝ) + (#(degreeFiber G d₃) : ℝ)) - (d₁ : ℝ) :=
    by
      have : (d₁ : ℝ) + 1 ≤ (#(degreeFiber G d₂) : ℝ) + (#(degreeFiber G d₃) : ℝ) := by
        exact_mod_cast hd₁_lt_s
      linarith
  have hd₁_ge6 : (6 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hs6
  have hprod_ge6 : (6 : ℝ) ≤
      (((#(degreeFiber G d₂) : ℝ) + (#(degreeFiber G d₃) : ℝ)) - (d₁ : ℝ)) * (d₁ : ℝ) := by
    have hmul := mul_le_mul hdiff_ge1 hd₁_ge6 (by norm_num) (by linarith)
    linarith
  have ht1_ge : (6 : ℝ) * 160 ≤
      (((#(degreeFiber G d₂) : ℝ) + (#(degreeFiber G d₃) : ℝ)) - (d₁ : ℝ)) * (d₁ : ℝ) *
        (((n - 1 : ℕ) : ℝ) ^ 2 - (d₁ : ℝ) ^ 2) :=
    mul_le_mul hprod_ge6 hsq160 (by norm_num) (by linarith)
  have hd₂_lt_n1 : (d₂ : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : d₂ ≤ n - 1)
  have hsq₂_nonneg : 0 ≤ ((n - 1 : ℕ) : ℝ) ^ 2 - (d₂ : ℝ) ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg d₂) hd₂_lt_n1 2)
  have ha_sub_r : (interFiberEdgeCount G d₁ d₂ : ℝ) ≤
      (#(degreeFiber G d₁) : ℝ) * ((d₁ : ℝ) - (#(degreeFiber G d₃) : ℝ)) := by
    have hcast : (((#(degreeFiber G d₁) * (d₁ - #(degreeFiber G d₃)) : ℕ) : ℝ)) =
        (#(degreeFiber G d₁) : ℝ) * ((d₁ : ℝ) - (#(degreeFiber G d₃) : ℝ)) := by
      push_cast [hν₃_le_d₁]
      rfl
    rw [← hcast]
    exact_mod_cast ha₁₂_sub
  have hle_r : (#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₂) : ℝ) ≤
      (interFiberEdgeCount G d₁ d₂ : ℝ) := by exact_mod_cast hle
  have ht2 : 0 ≤ ((#(degreeFiber G d₁) : ℝ) * ((d₁ : ℝ) - (#(degreeFiber G d₃) : ℝ)) -
      (interFiberEdgeCount G d₁ d₂ : ℝ)) * (((n - 1 : ℕ) : ℝ) ^ 2 - (d₁ : ℝ) ^ 2) :=
    mul_nonneg (sub_nonneg.mpr ha_sub_r) (by linarith)
  have ht3 : 0 ≤ ((interFiberEdgeCount G d₁ d₂ : ℝ) -
      (#(degreeFiber G d₃) : ℝ) * (#(degreeFiber G d₂) : ℝ)) *
      (((n - 1 : ℕ) : ℝ) ^ 2 - (d₂ : ℝ) ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hle_r) hsq₂_nonneg
  linarith

/-- **Strict split-join domination for tridegreed graphs (explicit degree-finset form)**: if `G` is
an `n`-order graph ($n \ge 11$) with `G.degreeFinset = {d₁, d₂, d₃}` and $d_1 < d_2 < d_3 = n - 1$,
then $cM_2(G) < cM_2(K_t + \overline{K}_{n - t})$ for some $t \in \mathbb{N}$ satisfying
$\frac{3}{10} n < t < \frac{4}{10} n$. -/
theorem complementarySecondZagrebIndex_lt_splitCliqueIndepJoin_of_degreeFinset_triple
    (G : SimpleGraph V) [DecidableRel G.Adj] {n d₁ d₂ d₃ : ℕ}
    (hcard : Fintype.card V = n) (hdeg_set : G.degreeFinset = {d₁, d₂, d₃})
    (hd₁₂ : d₁ < d₂) (hd₂₃ : d₂ < d₃) (hd₃ : d₃ = n - 1) (hn : 11 ≤ n) :
    ∃ t : ℕ, (3 / 10 : ℝ) * (n : ℝ) < (t : ℝ) ∧ (t : ℝ) < (4 / 10 : ℝ) * (n : ℝ) ∧
      complementarySecondZagrebIndex G <
        complementarySecondZagrebIndex (splitCliqueIndepJoin n t) := by
  rcases tridegreed_degreeFiber_bounds hcard hdeg_set hd₁₂ hd₂₃ hd₃ with
    ⟨_, hν₂, hν₃, _, _, hν₃_le_d₁, hd₁_le, _, _, _, _, _⟩
  rcases lt_or_ge (interFiberEdgeCount G d₁ d₂) (#(degreeFiber G d₃) * #(degreeFiber G d₂)) with
    hlt_a | hle_a
  · -- Case 1: a_{1,2} < ν₃ * ν₂
    have hlt := (complementarySecondZagrebIndex_lt_of_interFiberEdgeCount_lt hcard hdeg_set hd₁₂
      hd₂₃ hd₃ hlt_a).2
    exact exists_lt_splitCliqueIndepJoin_of_lt_and_gap hn hν₃ (by omega) hlt
      (gap_case1 hcard hdeg_set hd₁₂ hd₂₃ hd₃ hlt_a)
  · -- Case 2: ν₃ * ν₂ ≤ a_{1,2}
    rcases le_or_gt (#(degreeFiber G d₂) + #(degreeFiber G d₃)) d₁ with hs_le_d₁ | hd₁_lt_s
    · -- Case 2.1: ν₂ + ν₃ ≤ d₁
      by_cases hall_eq :
          #(degreeFiber G d₃) * #(degreeFiber G d₂) = interFiberEdgeCount G d₁ d₂ ∧
            #(degreeFiber G d₂) + #(degreeFiber G d₃) = d₁ ∧
            interFiberEdgeCount G d₁ d₂ = #(degreeFiber G d₁) * #(degreeFiber G d₂)
      · rcases hall_eq with ⟨heq₁, heq₂, heq₃⟩
        rcases complementarySecondZagrebIndex_eq_splitCliqueIndepJoin_of_case21_eq hcard hdeg_set
            hd₁₂ hd₂₃ hd₃ heq₁ heq₂ heq₃ with ⟨_, hhalf, hcm2_eq⟩
        obtain ⟨t, hlo, hhi, hlt⟩ :=
          exists_three_tenths_four_tenths_splitCliqueIndepJoin_gt_of_half_lt hn hhalf (by omega)
        exact ⟨t, hlo, hhi, hcm2_eq.trans_lt hlt⟩
      · have hlt := complementarySecondZagrebIndex_lt_splitCliqueIndepJoin_of_case21_strict hcard
          hdeg_set hd₁₂ hd₂₃ hd₃ hle_a hs_le_d₁ hall_eq
        exact exists_lt_splitCliqueIndepJoin_of_lt_and_gap hn (by omega) (by omega) hlt
          (gap_case21 hcard hdeg_set hd₁₂ hd₂₃ hd₃ hle_a hs_le_d₁)
    · -- Case 2.2: d₁ < ν₂ + ν₃
      have hlt := complementarySecondZagrebIndex_lt_splitCliqueIndepJoin_of_lt_add_degreeFiber
        hcard hdeg_set hd₁₂ hd₂₃ hd₃ hle_a hd₁_lt_s
      exact exists_lt_splitCliqueIndepJoin_of_lt_and_gap hn (by omega) (by omega) hlt
        (gap_case22 hcard hdeg_set hd₁₂ hd₂₃ hd₃ hle_a hd₁_lt_s)

/-- **Strict split-join domination for tridegreed graphs (`IsTridegreed` / `maxDegree` form)**:
every tridegreed graph `G` of order $n \ge 11$ with `G.maxDegree = n - 1` (which is automatically
connected) satisfies $cM_2(G) < cM_2(K_t + \overline{K}_{n - t})$ for some $t \in \mathbb{N}$ with
$\frac{3}{10} n < t < \frac{4}{10} n$. -/
theorem tridegreed_complementarySecondZagrebIndex_lt_splitCliqueIndepJoin (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (htri : IsTridegreed G) (hcard : Fintype.card V = n)
    (hmax : G.maxDegree = n - 1) (hn : 11 ≤ n) :
    ∃ t : ℕ, (3 / 10 : ℝ) * (n : ℝ) < (t : ℝ) ∧ (t : ℝ) < (4 / 10 : ℝ) * (n : ℝ) ∧
      complementarySecondZagrebIndex G <
        complementarySecondZagrebIndex (splitCliqueIndepJoin n t) := by
  obtain ⟨d₂, hd₁₂, hd₂₃, hset⟩ := htri.exists_minDegree_lt_lt_maxDegree
  exact complementarySecondZagrebIndex_lt_splitCliqueIndepJoin_of_degreeFinset_triple G hcard hset
    hd₁₂ hd₂₃ hmax hn

/-- No tridegreed graph `G` of order $n \ge 11$ with `G.maxDegree = n - 1` can maximize $cM_2$ over
connected graphs of order $n$. -/
theorem not_isConnectedCM2Maximizer_of_isTridegreed_maxDegree (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (htri : IsTridegreed G) (hcard : Fintype.card V = n)
    (hmax : G.maxDegree = n - 1) (hn : 11 ≤ n) :
    ¬ IsConnectedCM2Maximizer G := by
  intro hmaxG
  obtain ⟨t, ht_lo, ht_hi, hlt⟩ :=
    tridegreed_complementarySecondZagrebIndex_lt_splitCliqueIndepJoin G htri hcard hmax hn
  have hn_r : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ht1 : 1 ≤ t := by
    have : (3 : ℝ) < (t : ℝ) := by linarith
    have : 3 < t := by exact_mod_cast this
    omega
  have htn : t ≤ n := by
    have : (t : ℝ) < (n : ℝ) := by linarith
    exact le_of_lt (Nat.cast_lt.mp this)
  have hle := hmaxG.le_of_card_eq (splitCliqueIndepJoin n t)
    ((card_verts_splitCliqueIndepJoin htn).trans hcard.symm)
    (connected_splitCliqueIndepJoin ht1)
  linarith

/-- Every connected $cM_2$-maximizer `G` of order $n \ge 11$ with `G.maxDegree = n - 1` and at most
`3` distinct vertex degrees (`G.degreeComplexity ≤ 3`) is isomorphic to
$K_k + \overline{K}_{n - k}$ for an optimal clique order $k$ satisfying $k < \lceil n / 2 \rceil$.
-/
theorem maximizer_iso_splitCliqueIndepJoin_of_degreeComplexity_le_three
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hcard : Fintype.card V = n)
    (hdeg_le : G.degreeComplexity ≤ 3) (hmax : G.maxDegree = n - 1) (hn : 11 ≤ n)
    (hG : IsConnectedCM2Maximizer G) :
    ∃ k : ℕ, (k : ℤ) < ⌈(n : ℝ) / 2⌉ ∧ IsFurtulaOzOptimalCliqueOrder n k ∧
      Nonempty (G ≃g splitCliqueIndepJoin n k) := by
  have : Nonempty V := hG.connected.nonempty
  have hne0 : G.degreeComplexity ≠ 0 := by
    intro h0
    exact not_nonempty_iff.mpr (G.degreeComplexity_eq_zero_iff.mp h0) ‹Nonempty V›
  have hne1 : G.degreeComplexity ≠ 1 := by
    intro h1
    have hreg : G.IsRegular :=
      (hasNumDegrees_one_iff_isRegular G).mp ((hasNumDegrees_iff G 1).mpr h1)
    have hzero := complementarySecondZagrebIndex_eq_zero_of_isRegular G hreg
    have hle := hG.le_of_card_eq (splitCliqueIndepJoin n 1)
      ((card_verts_splitCliqueIndepJoin (by omega : 1 ≤ n)).trans hcard.symm)
      (connected_splitCliqueIndepJoin (le_refl 1))
    have hpos : (0 : ℝ) < complementarySecondZagrebIndex (splitCliqueIndepJoin n 1) := by
      rw [← cast_complementarySecondZagrebIndexNat,
        complementarySecondZagrebIndexNat_splitCliqueIndepJoin (by omega : 1 ≤ n)]
      have hsq : 1 ^ 2 < (n - 1) ^ 2 := Nat.pow_lt_pow_left (by omega : 1 < n - 1) (by decide)
      have h1 : 0 < 1 * (n - 1) * ((n - 1) ^ 2 - 1 ^ 2) :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      exact_mod_cast h1
    linarith
  have hne3 : G.degreeComplexity ≠ 3 := fun h3 ↦
    not_isConnectedCM2Maximizer_of_isTridegreed_maxDegree G ((isTridegreed_iff G).mpr h3) hcard
      hmax hn hG
  have hbi : IsBidegreed G := (isBidegreed_iff G).mpr (by omega)
  let k : ℕ := #(maxDegreeVerts G)
  obtain ⟨⟨hk1, hk2⟩, hle_k⟩ :=
    complementarySecondZagrebIndex_le_of_isBidegreed_maxDegree hG.connected hbi hcard hmax
      (rfl : #(maxDegreeVerts G) = k)
  have hkn : k ≤ n := by omega
  have hge_k : complementarySecondZagrebIndex (splitCliqueIndepJoin n k) ≤
      complementarySecondZagrebIndex G :=
    hG.le_of_card_eq (splitCliqueIndepJoin n k)
      ((card_verts_splitCliqueIndepJoin hkn).trans hcard.symm)
      (connected_splitCliqueIndepJoin hk1)
  rw [complementarySecondZagrebIndex_splitCliqueIndepJoin_real hkn] at hge_k
  have heq_k : complementarySecondZagrebIndex G =
      (k : ℝ) * ((n : ℝ) - (k : ℝ)) * (((n : ℝ) - 1) ^ 2 - (k : ℝ) ^ 2) :=
    le_antisymm hle_k hge_k
  obtain ⟨e⟩ := (complementarySecondZagrebIndex_eq_iff_iso_splitCliqueIndepJoin hG.connected hbi
    hcard hmax rfl).mp heq_k
  have hopt := (isFurtulaOzOptimalCliqueOrder_of_maximizer_iso (by omega) hcard hG e).1
  exact ⟨k, hopt.lt_ceil_div_two (by omega), hopt, ⟨e⟩⟩

end TridegreedDomination

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witnesses (`Fin 11` and `Fin 15`) -/

section ConcreteWitnesses

private lemma degree_eq_card_filter_univ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n) : G.degree u = #((Finset.univ : Finset (Fin n)).filter (G.Adj u)) := by
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp [G.mem_neighborFinset]

private lemma degreeFinset_and_cm2_of_degree_fn {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (f : Fin n → ℕ) (d₁ d₂ d₃ : ℕ) (hf : ∀ u : Fin n, G.degree u = f u)
    (himg : (Finset.univ : Finset (Fin n)).image f = {d₁, d₂, d₃})
    (hd₁₂ : d₁ < d₂) (hd₂₃ : d₂ < d₃) (hd₃ : d₃ = n - 1) :
    G.degreeFinset = {d₁, d₂, d₃} ∧
      complementarySecondZagrebIndexNat G =
        #(Finset.univ.filter (fun u ↦ f u = d₃)) *
            #(Finset.univ.filter (fun u ↦ f u = d₂)) * ((n - 1) ^ 2 - d₂ ^ 2) +
          #(Finset.univ.filter (fun u ↦ f u = d₃)) *
            #(Finset.univ.filter (fun u ↦ f u = d₁)) * ((n - 1) ^ 2 - d₁ ^ 2) +
          #(((Finset.univ.filter (fun u ↦ f u = d₁)) ×ˢ
              (Finset.univ.filter (fun u ↦ f u = d₂))).filter fun p ↦ G.Adj p.1 p.2) *
            (d₂ ^ 2 - d₁ ^ 2) := by
  have hdeg_set : G.degreeFinset = {d₁, d₂, d₃} := by
    rw [← himg]
    ext d
    simp [SimpleGraph.mem_degreeFinset_iff, hf]
  have hfib : ∀ d : ℕ, degreeFiber G d = Finset.univ.filter (fun u ↦ f u = d) := fun d ↦ by
    ext u
    simp [mem_degreeFiber_iff, hf]
  have hcm2 := complementarySecondZagrebIndexNat_eq_of_degreeFinset_triple_maxDegree
    (Fintype.card_fin n) hdeg_set hd₁₂ hd₂₃ hd₃
  rw [interFiberEdgeCount_eq_card_filter_product G (ne_of_lt hd₁₂), hfib d₁, hfib d₂,
    hfib d₃] at hcm2
  exact ⟨hdeg_set, hcm2⟩

/-- Explicit connected tridegreed graph $K_1 + (K_2 \oplus K_8)$ on `Fin 11`: vertex `0` is
universal (degree `10`), vertices `1, 2` form a `2`-clique joined only to `0` (degree `2`), and
vertices `3, …, 10` form an `8`-clique joined only to `0` (degree `8`). -/
@[nolint defsWithUnderscore]
def tridegreedWitness11 : SimpleGraph (Fin 11) where
  Adj u v :=
    u ≠ v ∧ (u.val = 0 ∨ v.val = 0 ∨ (1 ≤ u.val ∧ u.val ≤ 2 ∧ 1 ≤ v.val ∧ v.val ≤ 2) ∨
      (3 ≤ u.val ∧ 3 ≤ v.val))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hne, h0 | h0 | h12 | h3⟩
    · exact ⟨hne.symm, Or.inr (Or.inl h0)⟩
    · exact ⟨hne.symm, Or.inl h0⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inl ⟨h12.2.2.1, h12.2.2.2, h12.1, h12.2.1⟩))⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr ⟨h3.2, h3.1⟩))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `tridegreedWitness11`. -/
theorem tridegreedWitness11_def :
    tridegreedWitness11 =
      { Adj := fun u v ↦
          u ≠ v ∧ (u.val = 0 ∨ v.val = 0 ∨ (1 ≤ u.val ∧ u.val ≤ 2 ∧ 1 ≤ v.val ∧ v.val ≤ 2) ∨
            (3 ≤ u.val ∧ 3 ≤ v.val))
        symm := ⟨fun _ _ h ↦ by
          rcases h with ⟨hne, h0 | h0 | h12 | h3⟩
          · exact ⟨hne.symm, Or.inr (Or.inl h0)⟩
          · exact ⟨hne.symm, Or.inl h0⟩
          · exact ⟨hne.symm, Or.inr (Or.inr (Or.inl ⟨h12.2.2.1, h12.2.2.2, h12.1, h12.2.1⟩))⟩
          · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr ⟨h3.2, h3.1⟩))⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- Definitional adjacency predicate of `tridegreedWitness11`. -/
@[simp, grind =] theorem tridegreedWitness11_adj_iff (u v : Fin 11) :
    tridegreedWitness11.Adj u v ↔
      u ≠ v ∧ (u.val = 0 ∨ v.val = 0 ∨ (1 ≤ u.val ∧ u.val ≤ 2 ∧ 1 ≤ v.val ∧ v.val ≤ 2) ∨
        (3 ≤ u.val ∧ 3 ≤ v.val)) := Iff.rfl

/-- Decidability of adjacency in `tridegreedWitness11`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelTridegreedWitness11Adj : DecidableRel tridegreedWitness11.Adj :=
  fun u v ↦ decidable_of_iff _ (tridegreedWitness11_adj_iff u v).symm

/-- Exact degree set `{2, 8, 10}`, tridegreedness, connectedness, maximum degree `10`, and exact
index value `complementarySecondZagrebIndexNat tridegreedWitness11 = 480`. -/
theorem tridegreedWitness11_properties :
    tridegreedWitness11.degreeFinset = {2, 8, 10} ∧
      IsTridegreed tridegreedWitness11 ∧
      tridegreedWitness11.Connected ∧
      tridegreedWitness11.maxDegree = 10 ∧
      complementarySecondZagrebIndexNat tridegreedWitness11 = 480 := by
  let f : Fin 11 → ℕ := fun u ↦ if u.val = 0 then 10 else if u.val ≤ 2 then 2 else 8
  have hf_filt : ∀ u : Fin 11,
      #((Finset.univ : Finset (Fin 11)).filter (tridegreedWitness11.Adj u)) = f u := by decide
  have hf : ∀ u : Fin 11, tridegreedWitness11.degree u = f u := fun u ↦
    (degree_eq_card_filter_univ tridegreedWitness11 u).trans (hf_filt u)
  rcases degreeFinset_and_cm2_of_degree_fn tridegreedWitness11 f 2 8 10 hf (by decide) (by decide)
      (by decide) (by decide) with ⟨hdeg, hcm2_eq⟩
  rcases (exists_degreeFinset_triple_eq_card_sub_one_iff (Fintype.card_fin 11)).mp
      ⟨2, 8, 10, hdeg, by decide, by decide, by decide⟩ with ⟨htri, hconn, hmax⟩
  exact ⟨hdeg, htri, hconn, hmax, hcm2_eq.trans (by decide)⟩

/-- Non-vacuity instantiation on `tridegreedWitness11` (`n = 11`): all hypotheses hold
simultaneously, and $t = 4 \in (3.3, 4.4)$ witnesses
$cM_2(\mathrm{tridegreedWitness11}) = 480 < 2352 = cM_2(K_4 + \overline{K}_7)$. -/
theorem tridegreedWitness11_lt_splitCliqueIndepJoin :
    (3 / 10 : ℝ) * (11 : ℝ) < (4 : ℝ) ∧ (4 : ℝ) < (4 / 10 : ℝ) * (11 : ℝ) ∧
      complementarySecondZagrebIndex tridegreedWitness11 <
        complementarySecondZagrebIndex (splitCliqueIndepJoin 11 4) ∧
      (∃ t : ℕ, (3 / 10 : ℝ) * (11 : ℝ) < (t : ℝ) ∧ (t : ℝ) < (4 / 10 : ℝ) * (11 : ℝ) ∧
        complementarySecondZagrebIndex tridegreedWitness11 <
          complementarySecondZagrebIndex (splitCliqueIndepJoin 11 t)) := by
  rcases tridegreedWitness11_properties with ⟨_, htri, _, hmax, hcm2⟩
  have hlt4 : complementarySecondZagrebIndex tridegreedWitness11 <
      complementarySecondZagrebIndex (splitCliqueIndepJoin 11 4) := by
    rw [complementarySecondZagrebIndex_lt_iff_nat_lt, hcm2,
      complementarySecondZagrebIndexNat_splitCliqueIndepJoin (by decide : 4 ≤ 11)]
    decide
  exact ⟨by norm_num, by norm_num, hlt4,
    tridegreed_complementarySecondZagrebIndex_lt_splitCliqueIndepJoin tridegreedWitness11 htri
      (Fintype.card_fin 11) hmax (by decide)⟩

/-- Explicit connected tridegreed graph $K_6 + (K_2 \oplus \overline{K}_7)$ on `Fin 15` at the
boundary multiple-of-five order $n = 15$: vertices `0, …, 5` are universal (degree `14`), vertices
`6, 7` are adjacent to `0, …, 5` and to each other (degree `7`), and vertices `8, …, 14` form an
independent set joined only to `0, …, 5` (degree `6`). -/
@[nolint defsWithUnderscore]
def tridegreedBoundaryWitness15 : SimpleGraph (Fin 15) where
  Adj u v :=
    u ≠ v ∧ (u.val ≤ 5 ∨ v.val ≤ 5 ∨ (6 ≤ u.val ∧ u.val ≤ 7 ∧ 6 ≤ v.val ∧ v.val ≤ 7))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hne, hu5 | hv5 | h67⟩
    · exact ⟨hne.symm, Or.inr (Or.inl hu5)⟩
    · exact ⟨hne.symm, Or.inl hv5⟩
    · exact ⟨hne.symm, Or.inr (Or.inr ⟨h67.2.2.1, h67.2.2.2, h67.1, h67.2.1⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `tridegreedBoundaryWitness15`. -/
theorem tridegreedBoundaryWitness15_def :
    tridegreedBoundaryWitness15 =
      { Adj := fun u v ↦
          u ≠ v ∧ (u.val ≤ 5 ∨ v.val ≤ 5 ∨ (6 ≤ u.val ∧ u.val ≤ 7 ∧ 6 ≤ v.val ∧ v.val ≤ 7))
        symm := ⟨fun _ _ h ↦ by
          rcases h with ⟨hne, hu5 | hv5 | h67⟩
          · exact ⟨hne.symm, Or.inr (Or.inl hu5)⟩
          · exact ⟨hne.symm, Or.inl hv5⟩
          · exact ⟨hne.symm, Or.inr (Or.inr ⟨h67.2.2.1, h67.2.2.2, h67.1, h67.2.1⟩)⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- Definitional adjacency predicate of `tridegreedBoundaryWitness15`. -/
@[simp, grind =] theorem tridegreedBoundaryWitness15_adj_iff (u v : Fin 15) :
    tridegreedBoundaryWitness15.Adj u v ↔
      u ≠ v ∧ (u.val ≤ 5 ∨ v.val ≤ 5 ∨ (6 ≤ u.val ∧ u.val ≤ 7 ∧ 6 ≤ v.val ∧ v.val ≤ 7)) :=
  Iff.rfl

/-- Decidability of adjacency in `tridegreedBoundaryWitness15`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelTridegreedBoundaryWitness15Adj :
    DecidableRel tridegreedBoundaryWitness15.Adj :=
  fun u v ↦ decidable_of_iff _ (tridegreedBoundaryWitness15_adj_iff u v).symm

/-- At the boundary order $n = 15$ (where the optimal split join has $k = 6 = \frac{4}{10} \cdot 15$
with $cM_2 = 8640$), `tridegreedBoundaryWitness15` has degree set `{6, 7, 14}` and attains
$cM_2 = 8484 < 8550 = cM_2(K_5 + \overline{K}_{10})$ with $t = 5 \in (4.5, 6)$. -/
theorem tridegreedBoundaryWitness15_lt_splitCliqueIndepJoin :
    tridegreedBoundaryWitness15.degreeFinset = {6, 7, 14} ∧
      IsTridegreed tridegreedBoundaryWitness15 ∧
      tridegreedBoundaryWitness15.Connected ∧
      tridegreedBoundaryWitness15.maxDegree = 14 ∧
      complementarySecondZagrebIndexNat tridegreedBoundaryWitness15 = 8484 ∧
      (3 / 10 : ℝ) * (15 : ℝ) < (5 : ℝ) ∧ (5 : ℝ) < (4 / 10 : ℝ) * (15 : ℝ) ∧
      complementarySecondZagrebIndex tridegreedBoundaryWitness15 <
        complementarySecondZagrebIndex (splitCliqueIndepJoin 15 5) ∧
      (∃ t : ℕ, (3 / 10 : ℝ) * (15 : ℝ) < (t : ℝ) ∧ (t : ℝ) < (4 / 10 : ℝ) * (15 : ℝ) ∧
        complementarySecondZagrebIndex tridegreedBoundaryWitness15 <
          complementarySecondZagrebIndex (splitCliqueIndepJoin 15 t)) := by
  let f : Fin 15 → ℕ := fun u ↦ if u.val ≤ 5 then 14 else if u.val ≤ 7 then 7 else 6
  have hf_filt : ∀ u : Fin 15,
      #((Finset.univ : Finset (Fin 15)).filter (tridegreedBoundaryWitness15.Adj u)) = f u := by
    decide
  have hf : ∀ u : Fin 15, tridegreedBoundaryWitness15.degree u = f u := fun u ↦
    (degree_eq_card_filter_univ tridegreedBoundaryWitness15 u).trans (hf_filt u)
  rcases degreeFinset_and_cm2_of_degree_fn tridegreedBoundaryWitness15 f 6 7 14 hf (by decide)
      (by decide) (by decide) (by decide) with ⟨hdeg, hcm2_eq⟩
  rcases (exists_degreeFinset_triple_eq_card_sub_one_iff (Fintype.card_fin 15)).mp
      ⟨6, 7, 14, hdeg, by decide, by decide, by decide⟩ with ⟨htri, hconn, hmax⟩
  have hcm2 : complementarySecondZagrebIndexNat tridegreedBoundaryWitness15 = 8484 :=
    hcm2_eq.trans (by decide)
  have hlt5 : complementarySecondZagrebIndex tridegreedBoundaryWitness15 <
      complementarySecondZagrebIndex (splitCliqueIndepJoin 15 5) := by
    rw [complementarySecondZagrebIndex_lt_iff_nat_lt, hcm2,
      complementarySecondZagrebIndexNat_splitCliqueIndepJoin (by decide : 5 ≤ 15)]
    decide
  exact ⟨hdeg, htri, hconn, hmax, hcm2, by norm_num, by norm_num, hlt5,
    complementarySecondZagrebIndex_lt_splitCliqueIndepJoin_of_degreeFinset_triple
      tridegreedBoundaryWitness15 (Fintype.card_fin 15) hdeg (by decide) (by decide) (by decide)
      (by decide)⟩

end ConcreteWitnesses

end Papers.arxiv_2501_01295

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Vesna Iršič Chenoweth,
   Sandi Klavžar, Gang Zhang, "On $d$-distance $p$-packing domination number in strong
   products", arXiv:2510.02749, https://arxiv.org/abs/2510.02749. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PackingDomination
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.Combinatorics.SimpleGraph.StrongProduct.Metric
public import Papers.arxiv_2510_02749.TorusInfinity

/-!
# Strong Torus Lower Bound and Equality Regimes

Formalization of Theorem 5.4 of Bujtás, Iršič Chenoweth,
Klavžar, and Zhang, *"On $d$-distance $p$-packing domination number in strong products"*
(`arXiv:2510.02749`).

## Main declarations

- `Papers.arxiv_2510_02749.theorem_5_4_i_domSet`,
  `Papers.arxiv_2510_02749.theorem_5_4_i`,
  `Papers.arxiv_2510_02749.theorem_5_4_i_rat`,
  `Papers.arxiv_2510_02749.theorem_5_4_i_real`: lower bound
  $\lceil m / (2d + 1) \rceil \cdot \frac{n}{2d + 1} \le \gamma_d^p(C_m \boxtimes C_n)$.
- `Papers.arxiv_2510_02749.theorem_5_4_ii`: equality
  $\gamma_d^p(C_m \boxtimes C_n) = \gamma_d^p(C_m) \gamma_d^p(C_n)$ when
  $n \equiv 0 \pmod{2d + 1}$.
- `Papers.arxiv_2510_02749.theorem_5_4_iii`,
  `Papers.arxiv_2510_02749.theorem_5_4_iii_two_mul`,
  `Papers.arxiv_2510_02749.theorem_5_4_iii_two_mul_sub_one`: equality when
  $n \equiv r \pmod{2d + 1}$ and $(1 - r / (2d + 1)) \lceil m / (2d + 1) \rceil < 1$
  (in particular $r = 2d$ with $m \le 4d^2 + 2d$, and $r = 2d - 1$ with $m \le 2d^2 + d$).

## Source correspondence

- `\label{thm:eq-for-toruses}` (Theorem 5.4): `theorem_5_4_i_domSet`, `theorem_5_4_i`,
  `theorem_5_4_i_rat`, `theorem_5_4_i_real`, `theorem_5_4_ii`, `theorem_5_4_iii`,
  `theorem_5_4_iii_two_mul`, `theorem_5_4_iii_two_mul_sub_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_02749

open SimpleGraph
open PaperLib.SimpleGraph (edist_strongProd)

private lemma div_eq_of_mul_le_of_lt {a b q : ℕ} (hb : 0 < b)
    (hlo : q * b ≤ a) (hhi : a < (q + 1) * b) : a / b = q := by
  rw [Nat.mul_comm] at hhi
  exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hhi))
    ((Nat.le_div_iff_mul_le hb).mpr hlo)

private lemma card_closedBallFinset_cycleGraph_le (n d : ℕ) (x : Fin n) :
    ((cycleGraph n).closedBallFinset x d).card ≤ 2 * d + 1 := by
  have : NeZero n := x.neZero
  let S := (cycleGraph n).closedBallFinset x d
  let f : S → Fin (2 * d + 1) := fun ⟨y, hy⟩ ↦
    if h : (y - x).val ≤ d then ⟨(y - x).val, by omega⟩
    else ⟨d + (x - y).val, by
      rw [mem_closedBallFinset, edist_cycleGraph, cycleDist_def, Nat.cast_le] at hy
      have hmin := min_le_iff.mp hy; omega⟩
  have hinj : Function.Injective f := by
    rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq
    rw [mem_closedBallFinset, edist_cycleGraph, cycleDist_def, Nat.cast_le] at hy₁ hy₂
    have hmin₁ := min_le_iff.mp hy₁; have hmin₂ := min_le_iff.mp hy₂
    by_cases h₁ : (y₁ - x).val ≤ d <;> by_cases h₂ : (y₂ - x).val ≤ d
    · simp only [f, h₁, ↓reduceDIte, h₂, Fin.mk.injEq] at heq
      have hsub : y₁ - x = y₂ - x := Fin.ext heq
      exact Subtype.ext (by simpa using congrArg (· + x) hsub)
    · have hne0 : (x - y₂).val ≠ 0 := fun h0 ↦ h₂ (by
        have hyx : y₂ = x := (sub_eq_zero.mp (Fin.ext h0)).symm; simp [hyx])
      simp only [f, h₁, ↓reduceDIte, h₂, Fin.mk.injEq] at heq; omega
    · have hne0 : (x - y₁).val ≠ 0 := fun h0 ↦ h₁ (by
        have hyx : y₁ = x := (sub_eq_zero.mp (Fin.ext h0)).symm; simp [hyx])
      simp only [f, h₁, ↓reduceDIte, h₂, Fin.mk.injEq] at heq; omega
    · simp only [f, h₁, ↓reduceDIte, h₂, Fin.mk.injEq] at heq
      have hsub : x - y₁ = x - y₂ := Fin.ext (by omega)
      exact Subtype.ext (by simpa using congrArg (x - ·) hsub)
  calc ((cycleGraph n).closedBallFinset x d).card
      = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (Fin (2 * d + 1)) := Fintype.card_le_of_injective f hinj
    _ = 2 * d + 1 := Fintype.card_fin _

private lemma ceil_div_le_of_isDistDominatingSet_cycleGraph {n d : ℕ} {S : Finset (Fin n)}
    (hS : (cycleGraph n).IsDistDominatingSet d (S : Set (Fin n))) :
    (n + 2 * d) / (2 * d + 1) ≤ S.card := by
  classical
  have hcov : (Finset.univ : Finset (Fin n)) ⊆
      S.biUnion fun x ↦ (cycleGraph n).closedBallFinset x d := by
    intro v _; obtain ⟨x, hx, hdx⟩ := hS v
    exact Finset.mem_biUnion.mpr
      ⟨x, hx, mem_closedBallFinset.mpr (by rw [SimpleGraph.edist_comm]; exact hdx)⟩
  have hcard : n ≤ S.card * (2 * d + 1) := by
    calc n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
      _ ≤ (S.biUnion fun x ↦ (cycleGraph n).closedBallFinset x d).card := Finset.card_le_card hcov
      _ ≤ ∑ x ∈ S, ((cycleGraph n).closedBallFinset x d).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ S, (2 * d + 1) :=
          Finset.sum_le_sum fun x _ ↦ card_closedBallFinset_cycleGraph_le n d x
      _ = S.card * (2 * d + 1) := by simp
  have hlt : n + 2 * d < (2 * d + 1) * (S.card + 1) := by
    calc n + 2 * d ≤ S.card * (2 * d + 1) + 2 * d := Nat.add_le_add_right hcard _
      _ < S.card * (2 * d + 1) + (2 * d + 1) := by omega
      _ = (2 * d + 1) * (S.card + 1) := by ring
  exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)

/-- Dominating-set lower bound for strong toruses: every $d$-distance dominating set $S$ of
$C_m \boxtimes C_n$ satisfies $\lceil m / (2d + 1) \rceil \cdot n \le |S| (2d + 1)$. -/
theorem theorem_5_4_i_domSet (m n d : ℕ) (S : Finset (Fin m × Fin n))
    (hS : (cycleGraph m ⊠ cycleGraph n).IsDistDominatingSet d (S : Set (Fin m × Fin n))) :
    ((m + 2 * d) / (2 * d + 1)) * n ≤ S.card * (2 * d + 1) := by
  classical
  let Si : Fin n → Finset (Fin m × Fin n) := fun i ↦
    S.filter fun v ↦ v.2 ∈ (cycleGraph n).closedBallFinset i d
  have hrow : ∀ i : Fin n, (m + 2 * d) / (2 * d + 1) ≤ (Si i).card := by
    intro i
    have hdom : (cycleGraph m).IsDistDominatingSet d ((Si i).image Prod.fst : Set (Fin m)) := by
      intro x; obtain ⟨v, hvS, hdv⟩ := hS (x, i)
      rw [edist_strongProd, max_le_iff] at hdv
      have hvSi : v ∈ Si i := Finset.mem_filter.mpr
        ⟨Finset.mem_coe.mp hvS, mem_closedBallFinset.mpr hdv.2⟩
      exact ⟨v.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst hvSi), hdv.1⟩
    exact (ceil_div_le_of_isDistDominatingSet_cycleGraph hdom).trans Finset.card_image_le
  have hsum : ∑ i : Fin n, (Si i).card ≤ S.card * (2 * d + 1) := by
    calc ∑ i : Fin n, (Si i).card
        = ∑ i : Fin n, ∑ v ∈ S, if v.2 ∈ (cycleGraph n).closedBallFinset i d then 1 else 0 :=
          Finset.sum_congr rfl fun i _ ↦ Finset.card_filter _ _
      _ = ∑ v ∈ S, ∑ i : Fin n, if v.2 ∈ (cycleGraph n).closedBallFinset i d then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ v ∈ S, ((cycleGraph n).closedBallFinset v.2 d).card := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [← Finset.card_filter]; congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact mem_closedBallFinset_comm
      _ ≤ ∑ _v ∈ S, (2 * d + 1) :=
          Finset.sum_le_sum fun v _ ↦ card_closedBallFinset_cycleGraph_le n d v.2
      _ = S.card * (2 * d + 1) := by simp
  calc ((m + 2 * d) / (2 * d + 1)) * n
      = ∑ _i : Fin n, ((m + 2 * d) / (2 * d + 1)) := by simp [mul_comm]
    _ ≤ ∑ i : Fin n, (Si i).card := Finset.sum_le_sum fun i _ ↦ hrow i
    _ ≤ S.card * (2 * d + 1) := hsum

/-- Lower bound for strong toruses in cleared-denominator `ℕ∞` form: for all $m, n, d, p \ge 0$,
$\lceil m / (2d + 1) \rceil \cdot n \le \gamma_d^p(C_m \boxtimes C_n) \cdot (2d + 1)$. -/
theorem theorem_5_4_i (m n d p : ℕ) :
    (((m + 2 * d) / (2 * d + 1) * n : ℕ) : ℕ∞) ≤
      (cycleGraph m ⊠ cycleGraph n).packingDomNum d p * (2 * d + 1) := by
  by_cases htop : (cycleGraph m ⊠ cycleGraph n).packingDomNum d p = ⊤
  · have hne : (2 * (d : ℕ∞) + 1) ≠ 0 := by simp
    rw [htop, ENat.top_mul hne]; exact le_top
  · obtain ⟨S, hS, hcard⟩ := exists_isDistPackingDomSet_finset_card_eq (lt_top_iff_ne_top.mpr htop)
    rw [← hcard]; exact_mod_cast theorem_5_4_i_domSet m n d S hS.1

/-- Lower bound for strong toruses as an exact `ℚ` inequality when
$\gamma_d^p(C_m \boxtimes C_n) < \infty$:
$\lceil m / (2d + 1) \rceil \cdot \frac{n}{2d + 1} \le \gamma_d^p(C_m \boxtimes C_n)$. -/
theorem theorem_5_4_i_rat (m n d p : ℕ)
    (hfin : (cycleGraph m ⊠ cycleGraph n).packingDomNum d p < ⊤) :
    (((m + 2 * d) / (2 * d + 1) : ℕ) : ℚ) * ((n : ℚ) / (2 * d + 1)) ≤
      ((cycleGraph m ⊠ cycleGraph n).packingDomNum d p).toNat := by
  have h1 := theorem_5_4_i m n d p
  rw [← ENat.natCast_toNat hfin.ne] at h1
  have hnat : ((m + 2 * d) / (2 * d + 1)) * n ≤
      ((cycleGraph m ⊠ cycleGraph n).packingDomNum d p).toNat * (2 * d + 1) := by
    exact_mod_cast h1
  have hq : (((m + 2 * d) / (2 * d + 1) : ℕ) : ℚ) * (n : ℚ) ≤
      (((cycleGraph m ⊠ cycleGraph n).packingDomNum d p).toNat : ℚ) * (2 * d + 1) := by
    exact_mod_cast hnat
  have hpos : (0 : ℚ) < 2 * (d : ℚ) + 1 := by positivity
  rw [mul_div_assoc', div_le_iff₀ hpos]; exact hq

/-- Lower bound for strong toruses as an exact `ℝ` inequality when
$\gamma_d^p(C_m \boxtimes C_n) < \infty$. -/
theorem theorem_5_4_i_real (m n d p : ℕ)
    (hfin : (cycleGraph m ⊠ cycleGraph n).packingDomNum d p < ⊤) :
    (((m + 2 * d) / (2 * d + 1) : ℕ) : ℝ) * ((n : ℝ) / (2 * d + 1)) ≤
      ((cycleGraph m ⊠ cycleGraph n).packingDomNum d p).toNat := by
  have hrat := theorem_5_4_i_rat m n d p hfin
  have hreal : (((((m + 2 * d) / (2 * d + 1) : ℕ) : ℚ) * ((n : ℚ) / (2 * d + 1)) : ℚ) : ℝ) ≤
      ((((cycleGraph m ⊠ cycleGraph n).packingDomNum d p).toNat : ℚ) : ℝ) := by
    exact_mod_cast hrat
  simpa using hreal

private lemma packingDomNum_cycleGraph_eq_ceil_of_ne_top {m d p : ℕ}
    (hm : 3 ≤ m) (hfin : (cycleGraph m).packingDomNum d p ≠ ⊤) :
    (cycleGraph m).packingDomNum d p = (((m + 2 * d) / (2 * d + 1) : ℕ) : ℕ∞) := by
  by_cases hm_le : m ≤ 2 * d + 1
  · have h1 := packingDomNum_cycleGraph_of_le m d p hm hm_le
    have hdiv : (m + 2 * d) / (2 * d + 1) = 1 :=
      div_eq_of_mul_le_of_lt (by omega) (by omega) (by omega)
    rw [h1, hdiv, Nat.cast_one]
  · have hm2 : 2 * d + 2 ≤ m := by omega
    by_cases hp : p ≤ 2 * d
    · rw [packingDomNum_cycleGraph m d p hm hp hm2] at hfin ⊢
      split_ifs at hfin ⊢
      · rfl
      · exact absurd rfl hfin
    · exact absurd (packingDomNum_cycleGraph_of_two_mul_add_one_le m d p hm2 (by omega)) hfin

/-- Strong-torus equality in the divisible case: for $m, n \ge 3$, if $n \equiv 0 \pmod{2d + 1}$,
then $\gamma_d^p(C_m \boxtimes C_n) = \gamma_d^p(C_m) \gamma_d^p(C_n)$. -/
theorem theorem_5_4_ii (m n d p : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hdvd : n % (2 * d + 1) = 0) :
    (cycleGraph m ⊠ cycleGraph n).packingDomNum d p =
      (cycleGraph m).packingDomNum d p * (cycleGraph n).packingDomNum d p := by
  by_cases hG : (cycleGraph m).packingDomNum d p = ⊤
  · have hGH := theorem_3_6 hm hn hG
    have hH1 : (cycleGraph n).packingDomNum d p ≠ 0 := by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have h1 := one_le_packingDomNum_of_nonempty (cycleGraph n) d p
      intro h0; rw [h0] at h1; exact absurd h1 (by decide)
    rw [hGH, hG, ENat.top_mul hH1]
  by_cases hH : (cycleGraph n).packingDomNum d p = ⊤
  · have hGH := theorem_3_6_right hm hn hH
    have hG1 : (cycleGraph m).packingDomNum d p ≠ 0 := by
      have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
      have h1 := one_le_packingDomNum_of_nonempty (cycleGraph m) d p
      intro h0; rw [h0] at h1; exact absurd h1 (by decide)
    rw [hGH, hH, ENat.mul_top hG1]
  have hGm := packingDomNum_cycleGraph_eq_ceil_of_ne_top hm hG
  have hHn := packingDomNum_cycleGraph_eq_ceil_of_ne_top hn hH
  refine le_antisymm (packingDomNum_strongProd_le (cycleGraph m) (cycleGraph n) d p) ?_
  rw [hGm, hHn, ← Nat.cast_mul]
  have h1 := theorem_5_4_i m n d p
  have hn_eq : n = ((n + 2 * d) / (2 * d + 1)) * (2 * d + 1) := by
    have hdiv := Nat.div_add_mod n (2 * d + 1)
    rw [hdvd, add_zero, Nat.mul_comm] at hdiv
    have hq_eq : (n + 2 * d) / (2 * d + 1) = n / (2 * d + 1) :=
      div_eq_of_mul_le_of_lt (by omega) (by omega) (by linarith)
    rw [hq_eq, hdiv]
  have heq : (m + 2 * d) / (2 * d + 1) * n =
      ((m + 2 * d) / (2 * d + 1) * ((n + 2 * d) / (2 * d + 1))) * (2 * d + 1) := by
    conv_lhs => rw [hn_eq]
    ring
  rw [heq, Nat.cast_mul] at h1
  by_cases htop : (cycleGraph m ⊠ cycleGraph n).packingDomNum d p = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hk] at h1 ⊢
    have hnat : (m + 2 * d) / (2 * d + 1) * ((n + 2 * d) / (2 * d + 1)) * (2 * d + 1) ≤
        k * (2 * d + 1) := by
      exact_mod_cast h1
    exact_mod_cast Nat.le_of_mul_le_mul_right hnat (by omega)

/-- Strong-torus equality in the small-gap remainder regime: for $m, n \ge 3$, if
$r = n \bmod (2d + 1)$ satisfies $(1 - \frac{r}{2d + 1}) \lceil \frac{m}{2d + 1} \rceil < 1$, then
$\gamma_d^p(C_m \boxtimes C_n) = \gamma_d^p(C_m) \gamma_d^p(C_n)$. -/
theorem theorem_5_4_iii (m n d p : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hcond : (1 - ((n % (2 * d + 1) : ℕ) : ℚ) / (2 * d + 1)) *
      (((m + 2 * d) / (2 * d + 1) : ℕ) : ℚ) < 1) :
    (cycleGraph m ⊠ cycleGraph n).packingDomNum d p =
      (cycleGraph m).packingDomNum d p * (cycleGraph n).packingDomNum d p := by
  by_cases hG : (cycleGraph m).packingDomNum d p = ⊤
  · have hGH := theorem_3_6 hm hn hG
    have hH1 : (cycleGraph n).packingDomNum d p ≠ 0 := by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have h1 := one_le_packingDomNum_of_nonempty (cycleGraph n) d p
      intro h0; rw [h0] at h1; exact absurd h1 (by decide)
    rw [hGH, hG, ENat.top_mul hH1]
  by_cases hH : (cycleGraph n).packingDomNum d p = ⊤
  · have hGH := theorem_3_6_right hm hn hH
    have hG1 : (cycleGraph m).packingDomNum d p ≠ 0 := by
      have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
      have h1 := one_le_packingDomNum_of_nonempty (cycleGraph m) d p
      intro h0; rw [h0] at h1; exact absurd h1 (by decide)
    rw [hGH, hH, ENat.mul_top hG1]
  have hGm := packingDomNum_cycleGraph_eq_ceil_of_ne_top hm hG
  have hHn := packingDomNum_cycleGraph_eq_ceil_of_ne_top hn hH
  have hup := packingDomNum_strongProd_le (cycleGraph m) (cycleGraph n) d p
  rw [hGm, hHn, ← Nat.cast_mul] at hup ⊢
  have hfin : (cycleGraph m ⊠ cycleGraph n).packingDomNum d p < ⊤ :=
    lt_of_le_of_lt hup (ENat.natCast_lt_top _)
  set k := ((cycleGraph m ⊠ cycleGraph n).packingDomNum d p).toNat
  rw [← ENat.natCast_toNat hfin.ne] at hup ⊢
  have hk_le : k ≤ ((m + 2 * d) / (2 * d + 1)) * ((n + 2 * d) / (2 * d + 1)) := by
    exact_mod_cast hup
  set r := n % (2 * d + 1); set qm := (m + 2 * d) / (2 * d + 1); set qn := (n + 2 * d) / (2 * d + 1)
  have hqm_pos : 1 ≤ qm := Nat.div_pos (by omega) (by omega)
  have hr_ne : r ≠ 0 := by
    intro hr0
    change (1 - ((r : ℕ) : ℚ) / (2 * d + 1)) * (qm : ℚ) < 1 at hcond
    rw [hr0] at hcond
    simp only [Nat.cast_zero, zero_div, sub_zero, one_mul] at hcond
    have h1 : (1 : ℚ) ≤ qm := by exact_mod_cast hqm_pos
    linarith
  have hr_lt : r < 2 * d + 1 := Nat.mod_lt n (by omega)
  have hqn_eq : qn * (2 * d + 1) = n + 2 * d + 1 - r := by
    have hdiv := Nat.div_add_mod n (2 * d + 1)
    rw [Nat.mul_comm] at hdiv
    have hlo : (n / (2 * d + 1) + 1) * (2 * d + 1) ≤ n + 2 * d := by
      rw [Nat.add_mul, one_mul]; omega
    have hhi : n + 2 * d < (n / (2 * d + 1) + 1 + 1) * (2 * d + 1) := by
      rw [Nat.add_mul, Nat.add_mul, one_mul]; omega
    have hq_eq : qn = n / (2 * d + 1) + 1 := div_eq_of_mul_le_of_lt (by omega) hlo hhi
    rw [hq_eq, Nat.add_mul, one_mul]; omega
  have hrat_low := theorem_5_4_i_rat m n d p hfin
  change (qm : ℚ) * ((n : ℚ) / (2 * d + 1)) ≤ (k : ℚ) at hrat_low
  have hden : (2 * (d : ℚ) + 1) ≠ 0 := by positivity
  have hdiff : (qm : ℚ) * (qn : ℚ) - (qm : ℚ) * ((n : ℚ) / (2 * d + 1)) =
      (1 - (r : ℚ) / (2 * d + 1)) * (qm : ℚ) := by
    have hqn_q : (qn : ℚ) * (2 * d + 1) = (n : ℚ) + (2 * d + 1 : ℕ) - (r : ℚ) := by
      have h1 : qn * (2 * d + 1) + r = n + (2 * d + 1) := by omega
      have h1q : (qn : ℚ) * (2 * d + 1) + (r : ℚ) = (n : ℚ) + ((2 * d + 1 : ℕ) : ℚ) := by
        exact_mod_cast h1
      linarith
    have hqn_div : (qn : ℚ) = ((n : ℚ) + (2 * d + 1) - (r : ℚ)) / (2 * d + 1) := by
      rw [eq_div_iff hden]; push_cast at hqn_q; linarith
    rw [hqn_div]; field_simp; ring
  have hlt_one : (qm : ℚ) * (qn : ℚ) - (k : ℚ) < 1 := by linarith
  have hk_ge : qm * qn ≤ k := by
    by_contra hlt_k
    have h1 : k + 1 ≤ qm * qn := by omega
    have h1q : (k : ℚ) + 1 ≤ (qm : ℚ) * (qn : ℚ) := by exact_mod_cast h1
    linarith
  exact congrArg Nat.cast (le_antisymm hk_le hk_ge)

private lemma rat_packing_cond_of_nat {d r qm : ℕ} (hr : r ≤ 2 * d + 1)
    (hlt : qm * (2 * d + 1 - r) < 2 * d + 1) :
    (1 - (r : ℚ) / (2 * d + 1)) * (qm : ℚ) < 1 := by
  have hden : (0 : ℚ) < 2 * (d : ℚ) + 1 := by positivity
  have hsub : ((2 * d + 1 - r : ℕ) : ℚ) = 2 * (d : ℚ) + 1 - (r : ℚ) := by
    rw [Nat.cast_sub hr]; push_cast; ring
  have hq : (qm : ℚ) * (2 * (d : ℚ) + 1 - (r : ℚ)) < 2 * (d : ℚ) + 1 := by
    rw [← hsub]; exact_mod_cast hlt
  have heq : (1 - (r : ℚ) / (2 * d + 1)) * (qm : ℚ) =
      ((qm : ℚ) * (2 * (d : ℚ) + 1 - (r : ℚ))) / (2 * d + 1) := by
    field_simp
  rw [heq, div_lt_one hden]; exact hq

/-- Strong-torus equality for residue $r = 2d$: for $m, n \ge 3$, if
$n \equiv 2d \pmod{2d + 1}$ and $m \le 4d^2 + 2d$, then
$\gamma_d^p(C_m \boxtimes C_n) = \gamma_d^p(C_m) \gamma_d^p(C_n)$. -/
theorem theorem_5_4_iii_two_mul (m n d p : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hmod : n % (2 * d + 1) = 2 * d) (hmle : m ≤ 4 * d ^ 2 + 2 * d) :
    (cycleGraph m ⊠ cycleGraph n).packingDomNum d p =
      (cycleGraph m).packingDomNum d p * (cycleGraph n).packingDomNum d p := by
  have hd_pos : 1 ≤ d := by
    by_contra hd0; have hd0' : d = 0 := by omega
    subst hd0'; exact absurd hmod (by omega)
  refine theorem_5_4_iii m n d p hm hn ?_
  rw [hmod]
  have hqm : (m + 2 * d) / (2 * d + 1) ≤ 2 * d :=
    Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by nlinarith))
  have hsub : 2 * d + 1 - 2 * d = 1 := by omega
  exact rat_packing_cond_of_nat (by omega) (by rw [hsub, mul_one]; omega)

/-- Strong-torus equality for residue $r = 2d - 1$: for $m, n \ge 3$, if
$n \equiv 2d - 1 \pmod{2d + 1}$ and $m \le 2d^2 + d$, then
$\gamma_d^p(C_m \boxtimes C_n) = \gamma_d^p(C_m) \gamma_d^p(C_n)$. -/
theorem theorem_5_4_iii_two_mul_sub_one (m n d p : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hmod : n % (2 * d + 1) = 2 * d - 1) (hmle : m ≤ 2 * d ^ 2 + d) :
    (cycleGraph m ⊠ cycleGraph n).packingDomNum d p =
      (cycleGraph m).packingDomNum d p * (cycleGraph n).packingDomNum d p := by
  have hd_pos : 1 ≤ d := by
    by_contra hd0; have hd0' : d = 0 := by omega
    subst hd0'; exact absurd hmod (by omega)
  refine theorem_5_4_iii m n d p hm hn ?_
  rw [hmod]
  have hqm : (m + 2 * d) / (2 * d + 1) ≤ d :=
    Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by nlinarith))
  have hsub : 2 * d + 1 - (2 * d - 1) = 2 := by omega
  exact rat_packing_cond_of_nat (by omega) (by rw [hsub]; omega)

end Papers.arxiv_2510_02749

end

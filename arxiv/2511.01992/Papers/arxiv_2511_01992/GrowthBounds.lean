module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shreyas Singh, Zhuo Zhang, and AJ Hildebrand, "An Elementary Characterization of the
Gauss--Kuzmin Measure in the Theory of Continued Fractions", arXiv:2511.01992 (v1),
https://arxiv.org/abs/2511.01992v1 (Integers 25 (2025), Paper No. A89, 32 pp.). Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2511_01992.AsymptoticConjectures

/-!
# Unconditional Linear and Polynomial Growth Lower Bounds for Exceptional Tuples

Formalization of the unconditional lower bounds on `exceptionalTupleCount N n` (`f(N, n)`) from
Section 6 of Singh, Zhang, and Hildebrand: (1) the linear lower bound
`N - 3 ≤ exceptionalTupleCount N 4` (`4 ≤ N`) and the resulting logarithmic lower bound
`1 ≤ liminf_{N → ∞} log f(N, 4) / log N` (bundled with `IsBoundedUnder` and `IsCoboundedUnder`
non-degeneracy witnesses); and (2) the combinatorial subset-injection bound
`(N / 303).choose ⌊(n - 2) / 2⌋ ≤ exceptionalTupleCount N n` for all `n ≥ 4`, the polynomial growth
bound `C * N ^ ⌊(n - 2) / 2⌋ ≤ exceptionalTupleCount N n`, the unconditional logarithmic `liminf`
bound `⌊(n - 2) / 2⌋ ≤ liminf_{N → ∞} log f(N, n) / log N` (bundled with `IsBoundedUnder` and
`IsCoboundedUnder` witnesses), and the exponent bound `⌊(n - 2) / 2⌋ ≤ α` under both logarithmic
and strong power-law asymptotics under standard Lean axioms.

## Main declarations

`sub_three_le_exceptionalTupleCount_four`, `one_le_liminf_log_exceptionalTupleCount_four`,
`choose_div_le_exceptionalTupleCount`, `exists_pow_le_exceptionalTupleCount`,
`le_liminf_log_exceptionalTupleCount`, `le_exponent_of_tendsto_log_exceptionalTupleCount`,
`le_exponent_of_tendsto_div_rpow_exceptionalTupleCount`.

## Source correspondence

In `cf-uniqueness-final-revised2.tex` (`arXiv:2511.01992v1`):
- Section 6 (`L2284–2288`): `sub_three_le_exceptionalTupleCount_four`,
  `one_le_liminf_log_exceptionalTupleCount_four`.
- `\label{eq:fNn-asymptotic}`, `\label{eq:alphan-lower-bound}`
  (`L2368–2398`): `choose_div_le_exceptionalTupleCount`, `exists_pow_le_exceptionalTupleCount`,
  `le_liminf_log_exceptionalTupleCount`, `le_exponent_of_tendsto_log_exceptionalTupleCount`,
  `le_exponent_of_tendsto_div_rpow_exceptionalTupleCount`.

## Formalization Notes

None (in Section 6 L2287, the prose writes `liminf_{N → ∞} log f(N, 4) / log N = 1` and immediately
glosses it as "i.e., the lower bound in part (ii) of the conjecture"; the unconditional lower bound
proved from `f(N, 4) ≫ N` is `1 ≤ liminf_{N → ∞} log f(N, 4) / log N`).
-/

public section

namespace Papers.arxiv_2511_01992

open Filter Function Set Topology

/-! ### 1. Linear Lower Bound and `liminf` Bound for `n = 4` -/

section LengthFourLowerBounds

/-- Unconditional linear lower bound `N - 3 ≤ exceptionalTupleCount N 4` for all `N ≥ 4`. -/
theorem sub_three_le_exceptionalTupleCount_four {N : ℕ} (hN : 4 ≤ N) :
    N - 3 ≤ exceptionalTupleCount N 4 := by
  rw [exceptionalTupleCount_eq_ncard_hasNontrivialSymmetry]
  let E : Set (Finset ℕ) := {s ∈ ((Finset.Icc 1 N).powersetCard 4 : Set (Finset ℕ)) |
    ∃ b : List ℕ, b.Perm (s.sort (· ≤ ·)) ∧ HasNontrivialSymmetry b}
  have hE_fin : E.Finite := (Finset.finite_toSet _).subset fun _ h ↦ h.1
  let I : Set ℕ := (Finset.Icc 1 (N - 3) : Set ℕ)
  have hcard_I : I.ncard = N - 3 := by
    rw [Set.ncard_coe_finset, Nat.card_Icc]
    omega
  rw [← hcard_I]
  refine Set.ncard_le_ncard_of_injOn (fun t ↦ ([t + 1, 1, t + 3, t + 2] : List ℕ).toFinset)
    (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) hE_fin
  · obtain ⟨ht1, htN⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp ht)
    let a := [t + 1, 1, t + 3, t + 2]
    have ha_nod : a.Nodup := by
      dsimp [a]
      rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
      simp only [List.mem_cons, List.not_mem_nil, or_false, List.nodup_singleton, not_or, and_true]
      exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
    have ha_pow : a.toFinset ∈ (Finset.Icc 1 N).powersetCard 4 := by
      refine Finset.mem_powersetCard.mpr ⟨fun d hd ↦ ?_, ?_⟩
      · simp only [a, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd
        rw [Finset.mem_Icc]
        rcases hd with rfl | rfl | rfl | rfl <;> omega
      · rw [List.toFinset_card_of_nodup ha_nod]
        rfl
    have hperm : a.Perm (a.toFinset.sort (· ≤ ·)) :=
      (List.perm_ext_iff_of_nodup ha_nod (a.toFinset.sort_nodup (· ≤ ·))).mpr fun x ↦ by
        rw [Finset.mem_sort, List.mem_toFinset]
    exact ⟨Finset.mem_coe.mpr ha_pow, ⟨a, hperm, (hasNontrivialSymmetry_sporadic_quadruple ht1).2⟩⟩
  · dsimp only at heq
    obtain ⟨ht₁_pos, _⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp ht₁)
    obtain ⟨ht₂_pos, _⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp ht₂)
    have hm₁ : t₁ + 3 ∈ ([t₂ + 1, 1, t₂ + 3, t₂ + 2] : List ℕ).toFinset := by
      rw [← heq]; simp
    have hm₂ : t₂ + 3 ∈ ([t₁ + 1, 1, t₁ + 3, t₁ + 2] : List ℕ).toFinset := by
      rw [heq]; simp
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hm₁ hm₂
    omega

/-- Unconditional lower bound `1 ≤ liminf_{N → ∞} log f(N, 4) / log N`, bundled with
`IsBoundedUnder` and `IsCoboundedUnder` witnesses ensuring `Filter.liminf` is non-garbage. -/
theorem one_le_liminf_log_exceptionalTupleCount_four :
    IsBoundedUnder (· ≥ ·) atTop
      (fun N : ℕ ↦ Real.log (exceptionalTupleCount N 4 : ℝ) / Real.log (N : ℝ)) ∧
    IsCoboundedUnder (· ≥ ·) atTop
      (fun N : ℕ ↦ Real.log (exceptionalTupleCount N 4 : ℝ) / Real.log (N : ℝ)) ∧
    1 ≤ liminf (fun N : ℕ ↦ Real.log (exceptionalTupleCount N 4 : ℝ) / Real.log (N : ℝ)) atTop := by
  let g : ℕ → ℝ := fun N ↦ Real.log (exceptionalTupleCount N 4 : ℝ) / Real.log (N : ℝ)
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop g := by
    refine ⟨0, eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop 4] with N hN
    have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hf1 : (1 : ℝ) ≤ exceptionalTupleCount N 4 := by
      exact_mod_cast (sub_three_le_exceptionalTupleCount_four hN).trans' (by omega)
    exact div_nonneg (Real.log_nonneg hf1) hlogN
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop g := by
    refine ⟨4, eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop 4] with N hN
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hf1 : (0 : ℝ) < exceptionalTupleCount N 4 := by
      exact_mod_cast (sub_three_le_exceptionalTupleCount_four hN).trans_lt' (by omega)
    have hf_le_pow : (exceptionalTupleCount N 4 : ℝ) ≤ (N : ℝ) ^ 4 := by
      have hch := exceptionalTupleCount_le_choose N 4
      have hdesc := Nat.descFactorial_le_pow N 4
      rw [Nat.descFactorial_eq_factorial_mul_choose] at hdesc
      change 24 * N.choose 4 ≤ N ^ 4 at hdesc
      have hn : exceptionalTupleCount N 4 ≤ N ^ 4 := by omega
      exact_mod_cast hn
    rw [div_le_iff₀ hlogN_pos]
    calc
      Real.log (exceptionalTupleCount N 4 : ℝ) ≤ Real.log ((N : ℝ) ^ 4) :=
        Real.log_le_log hf1 hf_le_pow
      _ = 4 * Real.log (N : ℝ) := by rw [Real.log_pow]; ring
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop g := hbdd_above.isCobounded_ge
  refine ⟨hbdd_below, hcobdd, ?_⟩
  rw [le_liminf_iff hcobdd hbdd_below]
  intro y hy
  have htend : Tendsto (fun N : ℕ ↦ 1 - Real.log 2 / Real.log (N : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N : ℕ ↦ Real.log 2 / Real.log (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  filter_upwards [eventually_ge_atTop 6, htend.eventually (Ioi_mem_nhds hy)] with N hN hy_lt
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hf_ge : (N : ℝ) / 2 ≤ exceptionalTupleCount N 4 := by
    have hsub := sub_three_le_exceptionalTupleCount_four (by omega : 4 ≤ N)
    have h2 : N ≤ 2 * (N - 3) := by omega
    have hr : (N : ℝ) ≤ 2 * (exceptionalTupleCount N 4 : ℝ) := by
      exact_mod_cast h2.trans (Nat.mul_le_mul_left 2 hsub)
    linarith
  have hlow : 1 - Real.log 2 / Real.log (N : ℝ) ≤ g N := by
    dsimp [g]
    have hlog_le : Real.log ((N : ℝ) / 2) ≤ Real.log (exceptionalTupleCount N 4 : ℝ) :=
      Real.log_le_log (by positivity) hf_ge
    rw [Real.log_div hN_pos.ne' (by norm_num)] at hlog_le
    calc
      1 - Real.log 2 / Real.log (N : ℝ) = (Real.log (N : ℝ) - Real.log 2) / Real.log (N : ℝ) := by
        rw [sub_div, div_self hlogN_pos.ne']
      _ ≤ Real.log (exceptionalTupleCount N 4 : ℝ) / Real.log (N : ℝ) :=
        div_le_div_of_nonneg_right hlog_le hlogN_pos.le
  exact lt_of_lt_of_le hy_lt hlow

end LengthFourLowerBounds

/-! ### 2. Polynomial Growth Lower Bounds for General `n ≥ 4` -/

section GeneralLengthLowerBounds

private lemma exists_even_index_hit {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    ∃ r : ℕ, r < 2 * m ∧ r % 2 = 0 ∧ r ≠ 2 * m - 1 ∧
      (if r < m then m - 1 - r else r - m) = j.val := by
  rcases Nat.mod_two_eq_zero_or_one (m - 1 - j.val) with he | ho
  · refine ⟨m - 1 - j.val, by omega, he, by omega, ?_⟩
    have hlt : m - 1 - j.val < m := by omega
    simp only [hlt, ↓reduceIte]
    omega
  · refine ⟨m + j.val, by omega, by omega, by omega, ?_⟩
    have hlt : ¬ (m + j.val < m) := by omega
    simp only [hlt, ↓reduceIte]
    omega

/-- Combinatorial `(N / 303).choose ⌊(n - 2) / 2⌋` lower bound on `exceptionalTupleCount N n` for
all `n ≥ 4`, proved by injecting `⌊(n - 2) / 2⌋`-element subsets of `{1, …, N / 303}` into
unordered digit sets of duplicate-free strings from `nontrivialSymmetryFamily` (even `n`) and
`genAugmentString 3 ∘ genStableEvenFamily 3` (odd `n`). -/
theorem choose_div_le_exceptionalTupleCount {n : ℕ} (hn : 4 ≤ n) (N : ℕ) :
    (N / 303).choose ((n - 2) / 2) ≤ exceptionalTupleCount N n := by
  rw [exceptionalTupleCount_eq_ncard_hasNontrivialSymmetry]
  let E : Set (Finset ℕ) := {s ∈ ((Finset.Icc 1 N).powersetCard n : Set (Finset ℕ)) |
    ∃ b : List ℕ, b.Perm (s.sort (· ≤ ·)) ∧ HasNontrivialSymmetry b}
  have hE_fin : E.Finite := (Finset.finite_toSet _).subset fun _ h ↦ h.1
  let k := (n - 2) / 2
  let P_in := (Finset.Icc 1 (N / 303)).powersetCard k
  have hcard_in : (P_in : Set (Finset ℕ)).ncard = (N / 303).choose k := by
    rw [Set.ncard_coe_finset, Finset.card_powersetCard, Nat.card_Icc]
    simp
  rw [← hcard_in]
  rcases Nat.even_or_odd n with ⟨m', rfl⟩ | ⟨m', rfl⟩
  · obtain ⟨m, rfl⟩ : ∃ m, m' = m + 1 := ⟨m' - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    have hn_eq : (m + 1) + (m + 1) = 2 * m + 2 := by omega
    have hk_eq : k = m := by dsimp [k]; omega
    let uOf : Finset ℕ → Fin ((2 * m) / 2) → ℕ := fun S i ↦
      if h : i.val < (S.sort (· ≤ ·)).length then (S.sort (· ≤ ·))[i.val]'h else 0
    let φ : Finset ℕ → Finset ℕ := fun S ↦
      (nontrivialSymmetryFamily (2 * m + 2) fun i ↦ 4 * uOf S i + 1).toFinset
    have htail_opt : ∀ (S : Finset ℕ) (r : ℕ) (hr : r < 2 * m),
        (nontrivialSymmetryFamily (2 * m + 2) (fun i ↦ 4 * uOf S i + 1))[r + 2]? =
          some (if r = 2 * m - 1 then
              2 * (4 * uOf S ⟨if r < m then m - 1 - r else r - m, by split_ifs <;> omega⟩ + 1) + 1
            else
              (r % 2 + 1) *
                (4 * uOf S ⟨if r < m then m - 1 - r else r - m, by split_ifs <;> omega⟩ + 1)) := by
      intro S r hr
      let f : Fin ((2 * m) / 2) → ℕ := fun i ↦ 4 * uOf S i + 1
      have hsf_len : (stableFamily (2 * m) f).length = 2 * m := length_stableFamily (by omega) f
      have hsf_ne : stableFamily (2 * m) f ≠ [] := List.ne_nil_of_length_pos (by omega)
      rw [nontrivialSymmetryFamily_def, augmentString_def]
      change (2 :: 1 :: incrementLastBy 1 (stableFamily (2 * m) f))[r + 2]? = _
      rw [List.getElem?_cons_succ, List.getElem?_cons_succ,
        getElem?_incrementLastBy 1 hsf_ne (by rw [hsf_len]; exact hr),
        stableFamily_two_mul_getElem? hm f hr, hsf_len, Option.map_some, Option.some.injEq]
      dsimp only [f]
      rcases eq_or_ne r (2 * m - 1) with hlast | hlast
      · have hmod : (2 * m - 1) % 2 + 1 = 2 := by omega
        simp only [hlast, ↓reduceIte, hmod]
      · simp only [hlast, ↓reduceIte]
    refine Set.ncard_le_ncard_of_injOn φ (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_) hE_fin
    · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS)
      have hlen_sort : (S.sort (· ≤ ·)).length = m := by rw [Finset.length_sort, hcard, hk_eq]
      have hu_mem : ∀ i, uOf S i ∈ S := fun i ↦ by
        have hi : i.val < (S.sort (· ≤ ·)).length := by omega
        dsimp [uOf]; simp only [hi, ↓reduceDIte]
        exact (Finset.mem_sort _).mp (List.getElem_mem hi)
      have hu_bnd : ∀ i, 1 ≤ uOf S i ∧ uOf S i ≤ N / 303 :=
        fun i ↦ Finset.mem_Icc.mp (hsub (hu_mem i))
      have hN303 : 1 ≤ N / 303 := (hu_bnd ⟨0, by omega⟩).1.trans (hu_bnd ⟨0, by omega⟩).2
      have hu_inj : Injective (fun i ↦ 4 * uOf S i + 1) := by
        intro i₁ i₂ h4
        dsimp only at h4
        have hu_eq : uOf S i₁ = uOf S i₂ := by omega
        have hi₁ : i₁.val < (S.sort (· ≤ ·)).length := by omega
        have hi₂ : i₂.val < (S.sort (· ≤ ·)).length := by omega
        dsimp [uOf] at hu_eq
        simp only [hi₁, hi₂, ↓reduceDIte] at hu_eq
        have hfin := List.nodup_iff_injective_getElem.mp (S.sort_nodup (· ≤ ·))
          (a₁ := ⟨i₁.val, hi₁⟩) (a₂ := ⟨i₂.val, hi₂⟩) hu_eq
        exact Fin.ext (Fin.mk.inj hfin)
      let L := nontrivialSymmetryFamily (2 * m + 2) fun i ↦ 4 * uOf S i + 1
      have hL_nod : L.Nodup := nodup_nontrivialSymmetryFamily_even hm _
        (fun i ↦ by have := (hu_bnd i).1; omega) (fun _ ↦ by omega) hu_inj
      have hL_len : L.length = (m + 1) + (m + 1) := by
        rw [hn_eq]; exact length_nontrivialSymmetryFamily (by omega) _
      have hL_sym : HasNontrivialSymmetry L :=
        hasNontrivialSymmetry_nontrivialSymmetryFamily (by omega) _ fun _ ↦ by omega
      have hL_le : ∀ d ∈ L, 1 ≤ d ∧ d ≤ N := by
        intro d hd
        obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hd
        have hidx_lt : idx < 2 * m + 2 := by
          by_contra hge
          rw [List.getElem?_eq_none (by omega)] at hidx
          simp at hidx
        rcases idx with _ | _ | r
        · dsimp only [L] at hidx
          rw [nontrivialSymmetryFamily_def, augmentString_def] at hidx
          simp at hidx; omega
        · dsimp only [L] at hidx
          rw [nontrivialSymmetryFamily_def, augmentString_def] at hidx
          simp at hidx; omega
        · have hr : r < 2 * m := by omega
          have ht := htail_opt S r hr
          dsimp only [L] at hidx
          rw [hidx, Option.some.injEq] at ht
          let j : Fin ((2 * m) / 2) :=
            ⟨if r < m then m - 1 - r else r - m, by split_ifs <;> omega⟩
          have hj := hu_bnd j
          have hle2 : r % 2 + 1 ≤ 2 := by omega
          have h1le : 1 ≤ r % 2 + 1 := by omega
          have hprod_le : (r % 2 + 1) * (4 * uOf S j + 1) ≤ 2 * (4 * (N / 303) + 1) :=
            Nat.mul_le_mul hle2 (by omega)
          have hprod_ge : 1 ≤ (r % 2 + 1) * (4 * uOf S j + 1) :=
            Nat.mul_pos h1le (by omega)
          rcases eq_or_ne r (2 * m - 1) with hlast | hlast
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hlast)] at ht
            change d = 2 * (4 * uOf S j + 1) + 1 at ht
            omega
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hlast)] at ht
            change d = (r % 2 + 1) * (4 * uOf S j + 1) at ht
            omega
      have hpow : L.toFinset ∈ (Finset.Icc 1 N).powersetCard ((m + 1) + (m + 1)) :=
        Finset.mem_powersetCard.mpr
          ⟨fun d hd ↦ Finset.mem_Icc.mpr (hL_le d (List.mem_toFinset.mp hd)),
            by rw [List.toFinset_card_of_nodup hL_nod, hL_len]⟩
      have hperm : L.Perm (L.toFinset.sort (· ≤ ·)) :=
        (List.perm_ext_iff_of_nodup hL_nod (L.toFinset.sort_nodup (· ≤ ·))).mpr fun x ↦ by
          rw [Finset.mem_sort, List.mem_toFinset]
      exact ⟨Finset.mem_coe.mpr hpow, ⟨L, hperm, hL_sym⟩⟩
    · have hrec : ∀ S ∈ (P_in : Set (Finset ℕ)), ∀ x : ℕ, x ∈ S ↔ 1 ≤ x ∧ 4 * x + 1 ∈ φ S := by
        intro S hS x
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS)
        have hlen_sort : (S.sort (· ≤ ·)).length = m := by rw [Finset.length_sort, hcard, hk_eq]
        constructor
        · intro hxS
          have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (hsub hxS)).1
          obtain ⟨i, hxi⟩ := List.mem_iff_getElem?.mp ((Finset.mem_sort (· ≤ ·)).mpr hxS)
          have hi : i < m := by
            by_contra hge
            rw [List.getElem?_eq_none (by omega)] at hxi
            simp at hxi
          obtain ⟨r, hr, heven, hne_last, hidx_j⟩ := exists_even_index_hit hm ⟨i, hi⟩
          refine ⟨hx1, List.mem_toFinset.mpr (List.mem_iff_getElem?.mpr ⟨r + 2, ?_⟩)⟩
          rw [htail_opt S r hr, Option.some.injEq]
          simp only [hne_last, ↓reduceIte, heven, zero_add, one_mul]
          have hu_eq : uOf S ⟨if r < m then m - 1 - r else r - m, by split_ifs <;> omega⟩ = x := by
            have hi_sort : i < (S.sort (· ≤ ·)).length := by omega
            have hu_i : uOf S ⟨i, by omega⟩ = x := by
              dsimp [uOf]; simp only [hi_sort, ↓reduceDIte]
              rw [List.getElem?_eq_getElem hi_sort] at hxi
              exact Option.some.inj hxi
            exact (congrArg (uOf S) (Fin.ext hidx_j)).trans hu_i
          rw [hu_eq]
        · rintro ⟨hx1, hmem⟩
          obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp (List.mem_toFinset.mp hmem)
          have hlen_L :
              (nontrivialSymmetryFamily (2 * m + 2) (fun i ↦ 4 * uOf S i + 1)).length = 2 * m + 2 :=
            length_nontrivialSymmetryFamily (by omega) _
          have hidx_lt : idx < 2 * m + 2 := by
            by_contra hge
            rw [List.getElem?_eq_none (by omega)] at hidx
            simp at hidx
          rcases idx with _ | _ | r
          · rw [nontrivialSymmetryFamily_def, augmentString_def] at hidx
            simp at hidx
          · rw [nontrivialSymmetryFamily_def, augmentString_def] at hidx
            simp at hidx; omega
          · have hr : r < 2 * m := by omega
            rw [htail_opt S r hr, Option.some.injEq] at hidx
            let j : Fin ((2 * m) / 2) :=
              ⟨if r < m then m - 1 - r else r - m, by split_ifs <;> omega⟩
            have hj_mem : uOf S j ∈ S := by
              have hj_lt : j.val < (S.sort (· ≤ ·)).length := by omega
              dsimp [uOf]; simp only [hj_lt, ↓reduceDIte]
              exact (Finset.mem_sort _).mp (List.getElem_mem hj_lt)
            rcases eq_or_ne r (2 * m - 1) with hlast | hlast
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hlast)] at hidx
              change 2 * (4 * uOf S j + 1) + 1 = 4 * x + 1 at hidx
              omega
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hlast)] at hidx
              change (r % 2 + 1) * (4 * uOf S j + 1) = 4 * x + 1 at hidx
              rcases Nat.mod_two_eq_zero_or_one r with hp | hp
              · rw [hp] at hidx
                have hxeq : x = uOf S j := by omega
                rwa [hxeq]
              · rw [hp] at hidx; omega
      ext x
      rw [hrec S₁ hS₁ x, hrec S₂ hS₂ x, heq]
  · obtain ⟨m, rfl⟩ : ∃ m, m' = m + 1 := ⟨m' - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    have hk_eq : k = m := by dsimp [k]; omega
    let uOf : Finset ℕ → Fin m → ℕ := fun S i ↦
      if h : i.val < (S.sort (· ≤ ·)).length then (S.sort (· ≤ ·))[i.val]'h else 0
    let φ : Finset ℕ → Finset ℕ := fun S ↦
      (genAugmentString 3 (genStableEvenFamily 3 m fun i ↦ 24 * uOf S i + 1)).toFinset
    have htail_opt : ∀ (S : Finset ℕ) (r : ℕ) (hr : r < 2 * m),
        (genAugmentString 3 (genStableEvenFamily 3 m fun i ↦ 24 * uOf S i + 1))[r + 3]? =
          some (if r = 2 * m - 1 then
              12 * (24 * uOf S ⟨if r < m then m - 1 - r else r - m, by split_ifs <;> omega⟩ + 1) + 3
            else
              (if r % 2 = 0 then 1 else 12) *
                (24 * uOf S ⟨if r < m then m - 1 - r else r - m, by split_ifs <;> omega⟩ + 1)) := by
      intro S r hr
      let f : Fin m → ℕ := fun i ↦ 24 * uOf S i + 1
      have hsf_len : (genStableEvenFamily 3 m f).length = 2 * m := length_genStableEvenFamily 3 m f
      have hsf_ne : genStableEvenFamily 3 m f ≠ [] := List.ne_nil_of_length_pos (by omega)
      rw [genAugmentString_def, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, getElem?_incrementLastBy 3 hsf_ne (by rw [hsf_len]; exact hr),
        genStableEvenFamily_getElem? 3 hm f hr, hsf_len, Option.map_some, Option.some.injEq]
      have h3 : (3 : ℕ) ^ 2 + 3 = 12 := by norm_num
      rw [h3]
      dsimp only [f]
      rcases eq_or_ne r (2 * m - 1) with hlast | hlast
      · have hodd : (2 * m - 1) % 2 ≠ 0 := by omega
        simp only [hlast, ↓reduceIte, hodd]
      · simp only [hlast, ↓reduceIte]
    refine Set.ncard_le_ncard_of_injOn φ (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_) hE_fin
    · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS)
      have hlen_sort : (S.sort (· ≤ ·)).length = m := by rw [Finset.length_sort, hcard, hk_eq]
      have hu_mem : ∀ i, uOf S i ∈ S := fun i ↦ by
        have hi : i.val < (S.sort (· ≤ ·)).length := by omega
        dsimp [uOf]; simp only [hi, ↓reduceDIte]
        exact (Finset.mem_sort _).mp (List.getElem_mem hi)
      have hu_bnd : ∀ i, 1 ≤ uOf S i ∧ uOf S i ≤ N / 303 :=
        fun i ↦ Finset.mem_Icc.mp (hsub (hu_mem i))
      have hN303 : 1 ≤ N / 303 := (hu_bnd ⟨0, by omega⟩).1.trans (hu_bnd ⟨0, by omega⟩).2
      have hu_inj : Injective (fun i ↦ 24 * uOf S i + 1) := by
        intro i₁ i₂ h24
        dsimp only at h24
        have hu_eq : uOf S i₁ = uOf S i₂ := by omega
        have hi₁ : i₁.val < (S.sort (· ≤ ·)).length := by omega
        have hi₂ : i₂.val < (S.sort (· ≤ ·)).length := by omega
        dsimp [uOf] at hu_eq
        simp only [hi₁, hi₂, ↓reduceDIte] at hu_eq
        have hfin := List.nodup_iff_injective_getElem.mp (S.sort_nodup (· ≤ ·))
          (a₁ := ⟨i₁.val, hi₁⟩) (a₂ := ⟨i₂.val, hi₂⟩) hu_eq
        exact Fin.ext (Fin.mk.inj hfin)
      let L := genAugmentString 3 (genStableEvenFamily 3 m fun i ↦ 24 * uOf S i + 1)
      have hL_nod : L.Nodup := nodup_genAugmentString_genStableEvenFamily (by omega) hm _
        (fun _ ↦ by omega) (fun _ ↦ by omega) hu_inj
      have hL_len : L.length = 2 * (m + 1) + 1 := by
        dsimp [L]; rw [length_genAugmentString, length_genStableEvenFamily]; omega
      have hsf_len : (genStableEvenFamily 3 m (fun i ↦ 24 * uOf S i + 1)).length = 2 * m :=
        length_genStableEvenFamily 3 m _
      have hsf_ne : genStableEvenFamily 3 m (fun i ↦ 24 * uOf S i + 1) ≠ [] :=
        List.ne_nil_of_length_pos (by omega)
      have hL_sym : HasNontrivialSymmetry L :=
        hasNontrivialSymmetry_genAugmentString (by omega) hsf_ne
          (one_le_mem_genStableEvenFamily (by omega) _ fun _ ↦ by omega)
          (isGenStableString_genStableEvenFamily 3 m _)
      have hL_le : ∀ d ∈ L, 1 ≤ d ∧ d ≤ N := by
        intro d hd
        obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hd
        have hidx_lt : idx < 2 * m + 3 := by
          by_contra hge
          rw [List.getElem?_eq_none (by omega)] at hidx
          simp at hidx
        rcases idx with _ | _ | _ | r
        · dsimp only [L] at hidx; rw [genAugmentString_def] at hidx; simp at hidx; omega
        · dsimp only [L] at hidx; rw [genAugmentString_def] at hidx; simp at hidx; omega
        · dsimp only [L] at hidx; rw [genAugmentString_def] at hidx; simp at hidx; omega
        · have hr : r < 2 * m := by omega
          have ht := htail_opt S r hr
          dsimp only [L] at hidx
          rw [hidx, Option.some.injEq] at ht
          let j : Fin m := ⟨if r < m then m - 1 - r else r - m, by split_ifs <;> omega⟩
          have hj := hu_bnd j
          have hcoef_le : (if r % 2 = 0 then 1 else 12) ≤ 12 := by split_ifs <;> omega
          have hcoef_ge : 1 ≤ (if r % 2 = 0 then 1 else 12) := by split_ifs <;> omega
          have hprod_le : (if r % 2 = 0 then 1 else 12) * (24 * uOf S j + 1) ≤
              12 * (24 * (N / 303) + 1) := Nat.mul_le_mul hcoef_le (by omega)
          have hprod_ge : 1 ≤ (if r % 2 = 0 then 1 else 12) * (24 * uOf S j + 1) :=
            Nat.mul_pos hcoef_ge (by omega)
          rcases eq_or_ne r (2 * m - 1) with hlast | hlast
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hlast)] at ht
            change d = 12 * (24 * uOf S j + 1) + 3 at ht
            omega
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hlast)] at ht
            change d = (if r % 2 = 0 then 1 else 12) * (24 * uOf S j + 1) at ht
            omega
      have hpow : L.toFinset ∈ (Finset.Icc 1 N).powersetCard (2 * (m + 1) + 1) :=
        Finset.mem_powersetCard.mpr
          ⟨fun d hd ↦ Finset.mem_Icc.mpr (hL_le d (List.mem_toFinset.mp hd)),
            by rw [List.toFinset_card_of_nodup hL_nod, hL_len]⟩
      have hperm : L.Perm (L.toFinset.sort (· ≤ ·)) :=
        (List.perm_ext_iff_of_nodup hL_nod (L.toFinset.sort_nodup (· ≤ ·))).mpr fun x ↦ by
          rw [Finset.mem_sort, List.mem_toFinset]
      exact ⟨Finset.mem_coe.mpr hpow, ⟨L, hperm, hL_sym⟩⟩
    · have hrec : ∀ S ∈ (P_in : Set (Finset ℕ)), ∀ x : ℕ, x ∈ S ↔ 1 ≤ x ∧ 24 * x + 1 ∈ φ S := by
        intro S hS x
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS)
        have hlen_sort : (S.sort (· ≤ ·)).length = m := by rw [Finset.length_sort, hcard, hk_eq]
        constructor
        · intro hxS
          have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (hsub hxS)).1
          obtain ⟨i, hxi⟩ := List.mem_iff_getElem?.mp ((Finset.mem_sort (· ≤ ·)).mpr hxS)
          have hi : i < m := by
            by_contra hge
            rw [List.getElem?_eq_none (by omega)] at hxi
            simp at hxi
          obtain ⟨r, hr, heven, hne_last, hidx_j⟩ := exists_even_index_hit hm ⟨i, hi⟩
          refine ⟨hx1, List.mem_toFinset.mpr (List.mem_iff_getElem?.mpr ⟨r + 3, ?_⟩)⟩
          rw [htail_opt S r hr, Option.some.injEq]
          simp only [hne_last, ↓reduceIte, heven, one_mul]
          have hu_eq : uOf S ⟨if r < m then m - 1 - r else r - m, by split_ifs <;> omega⟩ = x := by
            have hi_sort : i < (S.sort (· ≤ ·)).length := by omega
            have hu_i : uOf S ⟨i, by omega⟩ = x := by
              dsimp [uOf]; simp only [hi_sort, ↓reduceDIte]
              rw [List.getElem?_eq_getElem hi_sort] at hxi
              exact Option.some.inj hxi
            exact (congrArg (uOf S) (Fin.ext hidx_j)).trans hu_i
          rw [hu_eq]
        · rintro ⟨hx1, hmem⟩
          obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp (List.mem_toFinset.mp hmem)
          have hlen_L :
              (genAugmentString 3 (genStableEvenFamily 3 m fun i ↦ 24 * uOf S i + 1)).length =
                2 * m + 3 := by
            rw [length_genAugmentString, length_genStableEvenFamily]
          have hidx_lt : idx < 2 * m + 3 := by
            by_contra hge
            rw [List.getElem?_eq_none (by omega)] at hidx
            simp at hidx
          rcases idx with _ | _ | _ | r
          · rw [genAugmentString_def] at hidx; simp at hidx; omega
          · rw [genAugmentString_def] at hidx; simp at hidx
          · rw [genAugmentString_def] at hidx; simp at hidx; omega
          · have hr : r < 2 * m := by omega
            rw [htail_opt S r hr, Option.some.injEq] at hidx
            let j : Fin m := ⟨if r < m then m - 1 - r else r - m, by split_ifs <;> omega⟩
            have hj_mem : uOf S j ∈ S := by
              have hj_lt : j.val < (S.sort (· ≤ ·)).length := by omega
              dsimp [uOf]; simp only [hj_lt, ↓reduceDIte]
              exact (Finset.mem_sort _).mp (List.getElem_mem hj_lt)
            rcases eq_or_ne r (2 * m - 1) with hlast | hlast
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hlast)] at hidx
              change 12 * (24 * uOf S j + 1) + 3 = 24 * x + 1 at hidx
              omega
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hlast)] at hidx
              rcases eq_or_ne (r % 2) 0 with hp | hp
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hp)] at hidx
                change 1 * (24 * uOf S j + 1) = 24 * x + 1 at hidx
                have hxeq : x = uOf S j := by omega
                rwa [hxeq]
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)] at hidx
                change 12 * (24 * uOf S j + 1) = 24 * x + 1 at hidx
                omega
      ext x
      rw [hrec S₁ hS₁ x, hrec S₂ hS₂ x, heq]

private lemma pow_le_descFactorial_of_two_mul_le {M k : ℕ} (hM : 2 * k ≤ M) :
    (M / 2) ^ k ≤ M.descFactorial k := by
  have hstep : ∀ j ≤ k, (M / 2) ^ j ≤ M.descFactorial j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j' ih =>
      rw [pow_succ, Nat.descFactorial_succ, mul_comm ((M / 2) ^ j')]
      exact Nat.mul_le_mul (by omega) (ih (by omega))
  exact hstep k le_rfl

/-- Polynomial growth lower bound: for each `n ≥ 4`, there exists `C > 0` such that
`C * N ^ ⌊(n - 2) / 2⌋ ≤ exceptionalTupleCount N n` eventually as `N → ∞`. -/
theorem exists_pow_le_exceptionalTupleCount {n : ℕ} (hn : 4 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      C * (N : ℝ) ^ ((n - 2) / 2) ≤ (exceptionalTupleCount N n : ℝ) := by
  let k := (n - 2) / 2
  have hk : 1 ≤ k := by dsimp [k]; omega
  let C : ℝ := 1 / ((k.factorial : ℝ) * (1212 : ℝ) ^ k)
  have hC_pos : 0 < C := by
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    positivity
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (1212 * k)] with N hN
  have hM : 2 * k ≤ N / 303 := by omega
  have hN_le : N ≤ 1212 * ((N / 303) / 2) := by omega
  have hpow_nat : N ^ k ≤ (1212 ^ k) * ((N / 303) / 2) ^ k := by
    calc
      N ^ k ≤ (1212 * ((N / 303) / 2)) ^ k := Nat.pow_le_pow_left hN_le k
      _ = (1212 ^ k) * ((N / 303) / 2) ^ k := Nat.mul_pow _ _ _
  have hdesc := pow_le_descFactorial_of_two_mul_le hM
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hdesc
  have hchoose := choose_div_le_exceptionalTupleCount hn N
  have hcomb_nat : N ^ k ≤ (k.factorial * 1212 ^ k) * exceptionalTupleCount N n := by
    calc
      N ^ k ≤ (1212 ^ k) * (k.factorial * (N / 303).choose k) :=
        hpow_nat.trans (Nat.mul_le_mul_left _ hdesc)
      _ = (k.factorial * 1212 ^ k) * (N / 303).choose k := by ring
      _ ≤ (k.factorial * 1212 ^ k) * exceptionalTupleCount N n := Nat.mul_le_mul_left _ hchoose
  have hcomb_real : (N : ℝ) ^ k ≤
      ((k.factorial : ℝ) * (1212 : ℝ) ^ k) * (exceptionalTupleCount N n : ℝ) := by
    exact_mod_cast hcomb_nat
  have hden_pos : (0 : ℝ) < (k.factorial : ℝ) * (1212 : ℝ) ^ k := by
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    positivity
  dsimp [C, k] at hcomb_real ⊢
  rwa [one_div_mul_eq_div, div_le_iff₀ hden_pos, mul_comm]

/-- Unconditional lower bound `⌊(n - 2) / 2⌋ ≤ liminf_{N → ∞} log f(N, n) / log N` for all
`n ≥ 4`, bundled with `IsBoundedUnder` and `IsCoboundedUnder` witnesses ensuring `Filter.liminf`
is non-degenerate. -/
theorem le_liminf_log_exceptionalTupleCount {n : ℕ} (hn : 4 ≤ n) :
    IsBoundedUnder (· ≥ ·) atTop
      (fun N : ℕ ↦ Real.log (exceptionalTupleCount N n : ℝ) / Real.log (N : ℝ)) ∧
    IsCoboundedUnder (· ≥ ·) atTop
      (fun N : ℕ ↦ Real.log (exceptionalTupleCount N n : ℝ) / Real.log (N : ℝ)) ∧
    (((n - 2) / 2 : ℕ) : ℝ) ≤
      liminf (fun N : ℕ ↦ Real.log (exceptionalTupleCount N n : ℝ) / Real.log (N : ℝ)) atTop := by
  let k := (n - 2) / 2
  have hk : 1 ≤ k := by dsimp [k]; omega
  let g : ℕ → ℝ := fun N ↦ Real.log (exceptionalTupleCount N n : ℝ) / Real.log (N : ℝ)
  obtain ⟨C, hC_pos, hev⟩ := exists_pow_le_exceptionalTupleCount hn
  have hlow_tend :
      Tendsto (fun N : ℕ ↦ (k : ℝ) + Real.log C / Real.log (N : ℝ)) atTop (𝓝 (k : ℝ)) := by
    have h0 : Tendsto (fun N : ℕ ↦ Real.log C / Real.log (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.add h0
  have hlow_ev : ∀ᶠ N : ℕ in atTop,
      (k : ℝ) + Real.log C / Real.log (N : ℝ) ≤ g N := by
    filter_upwards [eventually_ge_atTop 2, hev] with N hN hbound
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
    have hlog_le : Real.log (C * (N : ℝ) ^ k) ≤ Real.log (exceptionalTupleCount N n : ℝ) :=
      Real.log_le_log (by positivity) hbound
    rw [Real.log_mul hC_pos.ne' (pow_ne_zero k hN_pos.ne'), Real.log_pow] at hlog_le
    dsimp [g]
    calc
      (k : ℝ) + Real.log C / Real.log (N : ℝ) =
          (Real.log C + (k : ℝ) * Real.log (N : ℝ)) / Real.log (N : ℝ) := by
        field_simp [hlogN_pos.ne']; ring
      _ ≤ Real.log (exceptionalTupleCount N n : ℝ) / Real.log (N : ℝ) :=
        div_le_div_of_nonneg_right hlog_le hlogN_pos.le
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop g := by
    refine ⟨0, eventually_map.mpr ?_⟩
    filter_upwards [hlow_ev, hlow_tend.eventually (Ioi_mem_nhds hk_pos)] with N hlow hpos
    exact (le_of_lt hpos).trans hlow
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop g := by
    refine ⟨(n : ℝ), eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop 2, hev] with N hN hbound
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
    have hf_pos : (0 : ℝ) < exceptionalTupleCount N n := lt_of_lt_of_le (by positivity) hbound
    have hf_le_pow : (exceptionalTupleCount N n : ℝ) ≤ (N : ℝ) ^ n := by
      have hch := exceptionalTupleCount_le_choose N n
      have hdesc := Nat.descFactorial_le_pow N n
      rw [Nat.descFactorial_eq_factorial_mul_choose] at hdesc
      have hle_desc : N.choose n ≤ n.factorial * N.choose n :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos n)
      have hnat : exceptionalTupleCount N n ≤ N ^ n := hch.trans (hle_desc.trans hdesc)
      exact_mod_cast hnat
    dsimp [g]
    rw [div_le_iff₀ hlogN_pos]
    calc
      Real.log (exceptionalTupleCount N n : ℝ) ≤ Real.log ((N : ℝ) ^ n) :=
        Real.log_le_log hf_pos hf_le_pow
      _ = (n : ℝ) * Real.log (N : ℝ) := by rw [Real.log_pow]
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop g := hbdd_above.isCobounded_ge
  refine ⟨hbdd_below, hcobdd, ?_⟩
  rw [le_liminf_iff hcobdd hbdd_below]
  intro y hy
  filter_upwards [hlow_ev, hlow_tend.eventually (Ioi_mem_nhds hy)] with N hlow hy_lt
  exact lt_of_lt_of_le hy_lt hlow

/-- For `n ≥ 4`, any logarithmic growth exponent `α` satisfying
`lim_{N → ∞} log f(N, n) / log N = α` must satisfy `⌊(n - 2) / 2⌋ ≤ α`. -/
theorem le_exponent_of_tendsto_log_exceptionalTupleCount {n : ℕ} (hn : 4 ≤ n) {α : ℝ}
    (hlim : Tendsto (fun N : ℕ ↦ Real.log (exceptionalTupleCount N n : ℝ) / Real.log (N : ℝ))
      atTop (𝓝 α)) :
    (((n - 2) / 2 : ℕ) : ℝ) ≤ α := by
  let k := (n - 2) / 2
  obtain ⟨C, hC_pos, hev⟩ := exists_pow_le_exceptionalTupleCount hn
  have hlow_tend :
      Tendsto (fun N : ℕ ↦ (k : ℝ) + Real.log C / Real.log (N : ℝ)) atTop (𝓝 (k : ℝ)) := by
    have h0 : Tendsto (fun N : ℕ ↦ Real.log C / Real.log (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.add h0
  refine le_of_tendsto_of_tendsto hlow_tend hlim ?_
  filter_upwards [eventually_ge_atTop 2, hev] with N hN hbound
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hlog_le : Real.log (C * (N : ℝ) ^ k) ≤ Real.log (exceptionalTupleCount N n : ℝ) :=
    Real.log_le_log (by positivity) hbound
  rw [Real.log_mul hC_pos.ne' (pow_ne_zero k hN_pos.ne'), Real.log_pow] at hlog_le
  calc
    (k : ℝ) + Real.log C / Real.log (N : ℝ) =
        (Real.log C + (k : ℝ) * Real.log (N : ℝ)) / Real.log (N : ℝ) := by
      field_simp [hlogN_pos.ne']; ring
    _ ≤ Real.log (exceptionalTupleCount N n : ℝ) / Real.log (N : ℝ) :=
      div_le_div_of_nonneg_right hlog_le hlogN_pos.le

/-- For `n ≥ 4`, any real exponent `α` for which `(exceptionalTupleCount N n : ℝ) / N ^ α`
converges to a finite limit `c` as `N → ∞` must satisfy `⌊(n - 2) / 2⌋ ≤ α`. -/
theorem le_exponent_of_tendsto_div_rpow_exceptionalTupleCount {n : ℕ} (hn : 4 ≤ n) {α c : ℝ}
    (hlim : Tendsto (fun N : ℕ ↦ (exceptionalTupleCount N n : ℝ) / (N : ℝ) ^ α) atTop (𝓝 c)) :
    (((n - 2) / 2 : ℕ) : ℝ) ≤ α := by
  by_contra! hlt
  let k := (n - 2) / 2
  obtain ⟨C, hC_pos, hev_pow⟩ := exists_pow_le_exceptionalTupleCount hn
  have hsub_pos : 0 < (k : ℝ) - α := sub_pos.mpr hlt
  have hdiv_atTop : Tendsto (fun N : ℕ ↦ C * (N : ℝ) ^ ((k : ℝ) - α)) atTop atTop :=
    Tendsto.const_mul_atTop hC_pos
      ((tendsto_rpow_atTop hsub_pos).comp tendsto_natCast_atTop_atTop)
  have hev_gt : ∀ᶠ N : ℕ in atTop, c + 1 < C * (N : ℝ) ^ ((k : ℝ) - α) :=
    hdiv_atTop.eventually_gt_atTop (c + 1)
  have hev_lt : ∀ᶠ N : ℕ in atTop, (exceptionalTupleCount N n : ℝ) / (N : ℝ) ^ α < c + 1 :=
    hlim.eventually (Iio_mem_nhds (lt_add_one c))
  obtain ⟨N, hN1, hpow, hgt, hlt_c⟩ :=
    (eventually_ge_atTop 1 |>.and (hev_pow.and (hev_gt.and hev_lt))).exists
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hrpow_pos : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hN_pos α
  have hlow : C * (N : ℝ) ^ ((k : ℝ) - α) ≤ (exceptionalTupleCount N n : ℝ) / (N : ℝ) ^ α := by
    rw [Real.rpow_sub hN_pos, Real.rpow_natCast, mul_div_assoc']
    exact div_le_div_of_nonneg_right hpow hrpow_pos.le
  linarith

end GeneralLengthLowerBounds

end Papers.arxiv_2511_01992

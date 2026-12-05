module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ema Skottova, Raphael Steiner, "Critical
   edge sets in vertex-critical graphs", arXiv:2508.08703, https://arxiv.org/abs/2508.08703.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08703.PartialPeriodicity
public import Papers.arxiv_2508_08703.VertexCriticality
public import Papers.arxiv_2508_08703.Gluing
public import Papers.arxiv_2508_08703.CriticalOrder
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Lower-Bound Results (`main-thm`, `main-thm-short`, `thm:precise`, `thm:lowerbound`)

This module formalizes the main constructive lower bounds on `(k, r)`-graphs and the extremal
function `extremalEdgeCritCount` (`f_k(n)`) from Skottova and Steiner (*Critical edge sets in
vertex-critical graphs*, `arXiv:2508.08703`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
- `Papers.arxiv_2508_08703.critCirculant_isKRGraph` (`main-thm`, Section 4):
  `critCirculant k m q` is a `(k, r)`-graph for `k ≥ 5`, `4 ∣ q`, `q ≥ 24 * r + 12`, and
  `m > 18 * r + 2` (generalizing `r ≥ 1` to all `r : ℕ`).
- `Papers.arxiv_2508_08703.existsKRGraphOrder_of_mod_eq` (`main-thm-short`, Section 1):
  existence of `(k, r)`-graphs of order `n` when
  `n ≥ 8 * (k - 1) * (18 * r + 3) * (6 * r + 3) + 1` and
  `n ≡ 1 [MOD 8 * (k - 1) * (18 * r + 3)]`.
- `Papers.arxiv_2508_08703.existsKRGraphOrder_of_ge` (`thm:precise`, Section 2):
  existence of `(k, r)`-graphs for every sufficiently large order `n`.
- `Papers.arxiv_2508_08703.rpow_one_third_isBigO_extremalEdgeCritCount` (`thm:lowerbound`,
  Section 1) and `Papers.arxiv_2508_08703.tendsto_extremalEdgeCritCount_atTop` (`prob2` for
  `k ≥ 5`, Section 1): `f_k(n) = Ω(n ^ (1 / 3))` and `f_k(n) → ∞` as `n → ∞`.

## Source correspondence

Corresponds to `main.tex` lines 203–224, 295–309, and 372–412.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_08703

open SimpleGraph Finset

/-! ### 1. Circulant `(k, r)`-Graphs and Congruential Orders -/

section CirculantMain

private lemma isConsecutiveVerts_interval {N L : ℕ} (hN : 2 ≤ N) (hLN : L ≤ N) (b : ℤ) :
    IsConsecutiveVerts N
      (Set.range fun i : Fin L ↦ ((b + (i.val : ℤ) : ℤ) : ZMod N)) L := by
  have : NeZero N := ⟨by omega⟩
  refine ⟨fun i ↦ ((b + (i.val : ℤ) : ℤ) : ZMod N), ?_, rfl, fun j hj ↦ ?_⟩
  · intro i₁ i₂ heq
    have hsub : (i₁.val : ZMod N) = (i₂.val : ZMod N) := by
      have h1 := congrArg (· - (b : ZMod N)) heq
      simpa using h1
    have hval := congrArg ZMod.val hsub
    rw [ZMod.val_natCast_of_lt (i₁.isLt.trans_le hLN),
      ZMod.val_natCast_of_lt (i₂.isLt.trans_le hLN)] at hval
    exact Fin.ext hval
  · have hdiff : ((b + ((j : ℕ) : ℤ)) - (b + (((j + 1 : ℕ) : ℤ)))).natAbs ≤ N / 2 := by
      omega
    have hcd := cyclicDist_int_eq (N := N) hdiff
    exact hcd.trans (by omega)

private lemma exists_unaffected_subinterval {k r q m : ℕ} (hk : 5 ≤ k) (hq : 24 * r + 12 ≤ q)
    (hq_div : 4 ∣ q) (hm : 18 * r + 2 < m) (R : Finset (Sym2 (ZMod (orderN k m q))))
    (hR : R.card ≤ r) (b : ℤ) :
    ∃ S : Set (ZMod (orderN k m q)),
      IsConsecutiveVerts (orderN k m q) S (3 * periodLen k m) ∧
      S ⊆ Set.range (fun i : Fin ((orderN k m q - 1) / 4) ↦
        ((b + (i.val : ℤ) : ℤ) : ZMod (orderN k m q))) ∧
      ∀ v ∈ S, IsUnaffected (critCirculant k m q)
        ((critCirculant k m q).deleteEdges (R : Set (Sym2 (ZMod (orderN k m q))))) v := by
  classical
  let N := orderN k m q
  let n := periodLen k m
  let G := critCirculant k m q
  let G' := G.deleteEdges (R : Set (Sym2 (ZMod N)))
  let t := q / 4
  have hqt : q = 4 * t := (Nat.mul_div_cancel' hq_div).symm
  have ht : 6 * r + 3 ≤ t := by omega
  have hN_eq : N = 4 * (t * n) + 1 := by
    dsimp [N, n]
    rw [orderN_def, hqt, Nat.mul_assoc]
  have hN_sub : (N - 1) / 4 = t * n := by
    rw [hN_eq, Nat.add_sub_cancel, Nat.mul_div_right _ (by decide)]
  have hblocks_le : (2 * r + 1) * (3 * n) ≤ (N - 1) / 4 := by
    calc (2 * r + 1) * (3 * n)
        = (6 * r + 3) * n := by ring
      _ ≤ t * n := Nat.mul_le_mul_right n ht
      _ = (N - 1) / 4 := hN_sub.symm
  have hn_pos : 0 < n := periodLen_pos (by omega) (by omega)
  have hN_gt : (N - 1) / 4 < N := by
    rw [hN_sub, hN_eq]
    have htn : 0 < t * n := Nat.mul_pos (by omega) hn_pos
    omega
  let affected : Finset (ZMod N) := R.biUnion fun e ↦ {e.out.1, e.out.2}
  have haff_card : affected.card ≤ 2 * r := by
    calc affected.card
        ≤ ∑ e ∈ R, ({e.out.1, e.out.2} : Finset (ZMod N)).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ R, 2 := Finset.sum_le_sum fun e _ ↦ Finset.card_le_two
      _ = 2 * R.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ 2 * r := Nat.mul_le_mul_left 2 hR
  have hunaff_of_notMem : ∀ v : ZMod N, v ∉ affected → IsUnaffected G G' v := by
    intro v hv w
    rw [deleteEdges_adj]
    refine ⟨fun hadj ↦ ⟨hadj, fun hmem ↦ hv ?_⟩, And.left⟩
    rw [Finset.mem_coe] at hmem
    refine Finset.mem_biUnion.mpr ⟨s(v, w), hmem, ?_⟩
    have hmem_v : v ∈ s(s(v, w).out.1, s(v, w).out.2) := by
      have hout : s(s(v, w).out.1, s(v, w).out.2) = s(v, w) := Quot.out_eq s(v, w)
      rw [hout]
      exact Sym2.mem_mk_left v w
    simpa [Sym2.mem_iff] using hmem_v
  let block : Fin (2 * r + 1) → Finset (ZMod N) := fun u ↦
    (Finset.Ico (u.val * (3 * n)) ((u.val + 1) * (3 * n))).image
      fun j : ℕ ↦ ((b + (j : ℤ) : ℤ) : ZMod N)
  have hdisj : ∀ u₁ u₂ : Fin (2 * r + 1), u₁ ≠ u₂ → Disjoint (block u₁) (block u₂) := by
    intro u₁ u₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [Finset.mem_image] at hv₁ hv₂
    obtain ⟨j₁, hj₁, rfl⟩ := hv₁
    obtain ⟨j₂, hj₂, hj_eq⟩ := hv₂
    rw [Finset.mem_Ico] at hj₁ hj₂
    have hj₁_lt : j₁ < N := lt_of_lt_of_le (lt_of_lt_of_le hj₁.2
      (Nat.mul_le_mul_right (3 * n) (Nat.succ_le_of_lt u₁.isLt))) (hblocks_le.trans hN_gt.le)
    have hj₂_lt : j₂ < N := lt_of_lt_of_le (lt_of_lt_of_le hj₂.2
      (Nat.mul_le_mul_right (3 * n) (Nat.succ_le_of_lt u₂.isLt))) (hblocks_le.trans hN_gt.le)
    have hcast : (j₁ : ZMod N) = (j₂ : ZMod N) := by
      have h1 := congrArg (· - (b : ZMod N)) hj_eq.symm
      simpa using h1
    have hj_eq_nat : j₁ = j₂ := by
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt hj₁_lt, ZMod.val_natCast_of_lt hj₂_lt] at hval
    subst hj_eq_nat
    apply hne
    ext
    by_contra hval_ne
    rcases lt_or_gt_of_ne hval_ne with hlt | hlt
    · have : (u₁.val + 1) * (3 * n) ≤ u₂.val * (3 * n) := Nat.mul_le_mul_right (3 * n) hlt
      omega
    · have : (u₂.val + 1) * (3 * n) ≤ u₁.val * (3 * n) := Nat.mul_le_mul_right (3 * n) hlt
      omega
  have hex_u : ∃ u : Fin (2 * r + 1), Disjoint (block u) affected := by
    by_contra hno
    push Not at hno
    have hex_v : ∀ u : Fin (2 * r + 1), ∃ v, v ∈ block u ∧ v ∈ affected := fun u ↦
      Finset.not_disjoint_iff.mp (hno u)
    let f : Fin (2 * r + 1) → affected := fun u ↦ ⟨(hex_v u).choose, (hex_v u).choose_spec.2⟩
    have hf_inj : Function.Injective f := by
      intro u₁ u₂ heq
      by_contra hne
      have hmem₁ : (f u₁).1 ∈ block u₁ := (hex_v u₁).choose_spec.1
      have hmem₂ : (f u₁).1 ∈ block u₂ := by
        have h12 : (f u₁).1 = (f u₂).1 := congrArg Subtype.val heq
        rw [h12]
        exact (hex_v u₂).choose_spec.1
      exact Finset.disjoint_left.mp (hdisj u₁ u₂ hne) hmem₁ hmem₂
    have hcard_le := Fintype.card_le_of_injective f hf_inj
    rw [Fintype.card_fin, Fintype.card_coe] at hcard_le
    omega
  obtain ⟨u₀, hu₀⟩ := hex_u
  let b' : ℤ := b + (u₀.val : ℤ) * (3 * (n : ℤ))
  refine ⟨Set.range fun i : Fin (3 * n) ↦ ((b' + (i.val : ℤ) : ℤ) : ZMod N), ?_, ?_, ?_⟩
  · have h3n_le : 3 * n ≤ N := by
      have h1 : 3 * n ≤ (2 * r + 1) * (3 * n) := Nat.le_mul_of_pos_left (3 * n) (by omega)
      exact h1.trans (hblocks_le.trans hN_gt.le)
    exact isConsecutiveVerts_interval (by omega) h3n_le b'
  · rintro v ⟨i, rfl⟩
    have hj_lt : u₀.val * (3 * n) + i.val < (N - 1) / 4 := by
      have h1 : u₀.val * (3 * n) + i.val < (u₀.val + 1) * (3 * n) := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left i.isLt _
      have h2 : (u₀.val + 1) * (3 * n) ≤ (2 * r + 1) * (3 * n) :=
        Nat.mul_le_mul_right (3 * n) (Nat.succ_le_of_lt u₀.isLt)
      exact h1.trans_le (h2.trans hblocks_le)
    refine ⟨⟨u₀.val * (3 * n) + i.val, hj_lt⟩, ?_⟩
    simp only [b', Nat.cast_add, Nat.cast_mul]
    congr 1
    ring
  · rintro v ⟨i, rfl⟩
    apply hunaff_of_notMem
    refine Finset.disjoint_left.mp hu₀ ?_
    rw [Finset.mem_image]
    refine ⟨u₀.val * (3 * n) + i.val, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, ?_⟩, ?_⟩
    · rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left i.isLt _
    · simp only [b', Nat.cast_add, Nat.cast_mul]
      congr 1
      ring

/-- The circulant graph `critCirculant k m q` is a `(k, r)`-graph whenever `5 ≤ k`,
`24 * r + 12 ≤ q` with `4 ∣ q`, and `18 * r + 2 < m`. (The result holds for all natural numbers
`r`, generalizing the `r ≥ 1` hypothesis.) -/
theorem critCirculant_isKRGraph {k r q m : ℕ} (hk : 5 ≤ k) (hq : 24 * r + 12 ≤ q)
    (hq_div : 4 ∣ q) (hm : 18 * r + 2 < m) :
    IsKRGraph (critCirculant k m q) k r := by
  have hm1 : 1 ≤ m := by omega
  have hq2 : 2 ≤ q := by omega
  have hq_even : Even q := by
    obtain ⟨t, rfl⟩ := hq_div
    exact ⟨2 * t, by ring⟩
  let N := orderN k m q
  let n := periodLen k m
  let G := critCirculant k m q
  have hn_pos : 0 < n := periodLen_pos (by omega) hm1
  have hq_quarter : 3 ≤ q / 4 := by omega
  have hN_sub : (N - 1) / 4 = (q / 4) * n := by
    obtain ⟨t, ht⟩ := hq_div
    dsimp [N, n]
    rw [orderN_def, ht, Nat.add_sub_cancel, Nat.mul_assoc, Nat.mul_div_right _ (by decide),
      Nat.mul_div_right _ (by decide)]
  have hn_lt_quarter : n < (N - 1) / 4 := by
    rw [hN_sub]
    calc n = 1 * n := (one_mul n).symm
      _ < 3 * n := Nat.mul_lt_mul_of_pos_right (by decide) hn_pos
      _ ≤ (q / 4) * n := Nat.mul_le_mul_right n hq_quarter
  have hquarter_le_half : (N - 1) / 4 ≤ N / 2 := by omega
  have hN_ge : 2 ≤ N := by
    have : 0 < (N - 1) / 4 := lt_trans hn_pos hn_lt_quarter
    omega
  have hdel : ∀ R : Finset (Sym2 (ZMod N)), R.card ≤ r →
      ¬ (G.deleteEdges (R : Set (Sym2 (ZMod N)))).Colorable (k - 1) := by
    intro R hR ⟨φ⟩
    let G' := G.deleteEdges (R : Set (Sym2 (ZMod N)))
    have hper_step : ∀ b : ℤ, φ (b : ZMod N) = φ ((b + (n : ℤ) : ℤ) : ZMod N) := by
      intro b
      obtain ⟨S, hS_consec, hS_sub, hS_unaff⟩ :=
        exists_unaffected_subinterval hk hq hq_div hm R hR b
      let S' : Set (ZMod N) :=
        Set.range fun i : Fin ((N - 1) / 4) ↦ ((b + (i.val : ℤ) : ℤ) : ZMod N)
      have hS'_consec : IsConsecutiveVerts N S' ((N - 1) / 4) :=
        isConsecutiveVerts_interval hN_ge (by omega) b
      have hper := partialPeriodicityLemma hk hm hq hq_div hR rfl hS_consec le_rfl hS_unaff
        hS'_consec le_rfl hS_sub φ
      have hb_mem : (b : ZMod N) ∈ S' :=
        ⟨⟨0, lt_trans hn_pos hn_lt_quarter⟩, by simp⟩
      have hbn_mem : ((b + (n : ℤ) : ℤ) : ZMod N) ∈ S' :=
        ⟨⟨n, hn_lt_quarter⟩, by simp⟩
      have hdist : ZMod.cyclicDist (b : ZMod N) ((b + (n : ℤ) : ℤ) : ZMod N) = n := by
        have hle : (b - (b + (n : ℤ))).natAbs ≤ N / 2 := by
          calc (b - (b + (n : ℤ))).natAbs = n := by omega
            _ ≤ N / 2 := hn_lt_quarter.le.trans hquarter_le_half
        rw [cyclicDist_int_eq (N := N) hle]
        omega
      exact hper _ hb_mem _ hbn_mem hdist
    have hper_mul : ∀ (j : ℕ) (b : ℤ),
        φ (b : ZMod N) = φ ((b + (j : ℤ) * (n : ℤ) : ℤ) : ZMod N) := by
      intro j b
      induction j generalizing b with
      | zero => simp
      | succ j ih =>
        have hstep : φ (b : ZMod N) = φ ((b + (n : ℤ) : ℤ) : ZMod N) := hper_step b
        have hrec := ih (b + (n : ℤ))
        refine hstep.trans (hrec.trans ?_)
        congr 1
        push_cast
        ring
    obtain ⟨S₀, hS₀_consec, _, hS₀_unaff⟩ :=
      exists_unaffected_subinterval hk hq hq_div hm R hR 0
    obtain ⟨idx, -, rfl, -⟩ := hS₀_consec
    let v₀ : ZMod N := idx ⟨0, by omega⟩
    have hv₀_unaff : IsUnaffected G G' v₀ := hS₀_unaff v₀ (Set.mem_range_self _)
    let b₀ : ℤ := (v₀.val : ℤ)
    have hq_eq : φ (b₀ : ZMod N) = φ ((b₀ - 1 : ℤ) : ZMod N) := by
      have h1 := hper_mul q b₀
      have hqn : ((b₀ + (q : ℤ) * (n : ℤ) : ℤ) : ZMod N) = ((b₀ - 1 : ℤ) : ZMod N) := by
        have hN_zmod : ((q * n : ℕ) : ZMod N) + 1 = 0 := by
          rw [← Nat.cast_one, ← Nat.cast_add, show q * n + 1 = N from (orderN_def k m q).symm,
            ZMod.natCast_self]
        have hneg : ((q * n : ℕ) : ZMod N) = -1 := eq_neg_of_add_eq_zero_left hN_zmod
        push_cast
        rw [← Nat.cast_mul, hneg]
        ring
      exact h1.trans (hqn ▸ rfl)
    have hadj_G : G.Adj (b₀ : ZMod N) ((b₀ - 1 : ℤ) : ZMod N) := by
      refine critCirculant_adj_of_int (by omega) hm1 hq2 hq_even ?_
      have hd1 : (b₀ - (b₀ - 1)).natAbs = 1 := by omega
      rw [hd1]
      exact mem_distSet_iff.mpr (Or.inl (mem_distSet1_iff.mpr ⟨by decide, by omega⟩))
    have hadj_G' : G'.Adj (b₀ : ZMod N) ((b₀ - 1 : ℤ) : ZMod N) := by
      have hb₀_eq : (b₀ : ZMod N) = v₀ := ZMod.natCast_zmod_val v₀
      rw [hb₀_eq] at hadj_G ⊢
      exact (hv₀_unaff.adj_iff _).mp hadj_G
    exact φ.valid hadj_G' hq_eq
  have hvc : G.IsVertexCritical k := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_rhs => rw [hk_eq]
    exact isVertexCritical_succ_iff_colorable.mpr
      ⟨by simpa using hdel ∅ (Nat.zero_le r), colorabilityLemma hk hm1 hq2 hq_even⟩
  exact (isKRGraph_iff_finset (by omega : 1 ≤ k)).mpr ⟨hvc, hdel⟩

/-- For every `k ≥ 5`, `r : ℕ`, and `n ≥ 8 * (k - 1) * (18 * r + 3) * (6 * r + 3) + 1` with
`n ≡ 1 [MOD 8 * (k - 1) * (18 * r + 3)]`, there exists a `(k, r)`-graph of order `n`. (The
result holds for all natural numbers `r`, generalizing `r ≥ 1`.) -/
theorem existsKRGraphOrder_of_mod_eq {k r n : ℕ} (hk : 5 ≤ k)
    (hn : 8 * (k - 1) * (18 * r + 3) * (6 * r + 3) + 1 ≤ n)
    (hmod : n ≡ 1 [MOD 8 * (k - 1) * (18 * r + 3)]) :
    ExistsKRGraphOrder k r n := by
  let m := 18 * r + 3
  let M := 8 * (k - 1) * m
  let q := (n - 1) / periodLen k m
  have hm : 18 * r + 2 < m := by omega
  have hm1 : 1 ≤ m := by omega
  have hn_pos : 0 < periodLen k m := periodLen_pos (by omega) hm1
  have hM_gt1 : 1 < M := by
    dsimp [M, m]
    have hk4 : 4 ≤ k - 1 := by omega
    nlinarith
  have hn1 : 1 ≤ n := by omega
  have hM_dvd : M ∣ n - 1 := by
    change n % M = 1 % M at hmod
    rw [Nat.mod_eq_of_lt hM_gt1] at hmod
    have hdiv := Nat.div_add_mod n M
    exact ⟨n / M, by omega⟩
  have h4n_dvd_M : 4 * periodLen k m ∣ M := by
    rw [periodLen_def]
    split_ifs
    · exact ⟨2, by dsimp [M]; ring⟩
    · exact ⟨1, by dsimp [M]; ring⟩
  have h4n_dvd : 4 * periodLen k m ∣ n - 1 := h4n_dvd_M.trans hM_dvd
  obtain ⟨t, ht⟩ := h4n_dvd
  have hq_eq : q = 4 * t := by
    dsimp [q]
    rw [ht, show 4 * periodLen k m * t = (4 * t) * periodLen k m by ring,
      Nat.mul_div_left _ hn_pos]
  have hq_div : 4 ∣ q := ⟨t, hq_eq⟩
  have horder : orderN k m q = n := by
    rw [orderN_def, hq_eq, show 4 * t * periodLen k m = 4 * periodLen k m * t by ring, ← ht]
    exact Nat.sub_add_cancel hn1
  have h4n_le_M : 4 * periodLen k m ≤ M := Nat.le_of_dvd (by omega) h4n_dvd_M
  have hq_ge : 24 * r + 12 ≤ q := by
    have h1 : (24 * r + 12) * periodLen k m ≤ q * periodLen k m := by
      calc (24 * r + 12) * periodLen k m
          = (6 * r + 3) * (4 * periodLen k m) := by ring
        _ ≤ (6 * r + 3) * M := Nat.mul_le_mul_left _ h4n_le_M
        _ = M * (6 * r + 3) := Nat.mul_comm _ _
        _ ≤ n - 1 := by change 8 * (k - 1) * (18 * r + 3) * (6 * r + 3) ≤ n - 1; omega
        _ = q * periodLen k m := by rw [← horder, orderN_def, Nat.add_sub_cancel]
    exact Nat.le_of_mul_le_mul_right h1 hn_pos
  have hkr := critCirculant_isKRGraph hk hq_ge hq_div hm
  exact existsKRGraphOrder_of_card_eq ((ZMod.card (orderN k m q)).trans horder) hkr

end CirculantMain

/-! ### 2. All Sufficiently Large Orders, `Ω(n ^ (1 / 3))` Lower Bound, and `f_k(n) → ∞` -/

section AsymptoticLowerBound

/-- For every `k ≥ 5` and `r : ℕ`, there exists a `(k, r)`-graph of every order
`n ≥ 8 * (k - 1) * (18 * r + 3) * (16 * (k - 2) * (k - 1) * (18 * r + 3) * (6 * r + 3) + 2)`.
(The result holds for all natural numbers `r`, generalizing `r ≥ 1`.) -/
theorem existsKRGraphOrder_of_ge {k r n : ℕ} (hk : 5 ≤ k)
    (hn : 8 * (k - 1) * (18 * r + 3) *
      (16 * (k - 2) * (k - 1) * (18 * r + 3) * (6 * r + 3) + 2) ≤ n) :
    ExistsKRGraphOrder k r n := by
  let M := 8 * (k - 1) * (18 * r + 3)
  have hM_pos : 0 < M := by
    dsimp [M]
    have hk4 : 4 ≤ k - 1 := by omega
    positivity
  let x := n / M - 1
  let h := M + n % M
  have hdiv_ge : 2 * (k - 2) * M * (6 * r + 3) + 2 ≤ n / M := by
    refine (Nat.le_div_iff_mul_le hM_pos).mpr ?_
    calc (2 * (k - 2) * M * (6 * r + 3) + 2) * M
        = M * (16 * (k - 2) * (k - 1) * (18 * r + 3) * (6 * r + 3) + 2) := by
          dsimp [M]; ring
      _ ≤ n := hn
  have hx_ge : 2 * (k - 2) * M * (6 * r + 3) + 1 ≤ x := by omega
  have hn_eq : M * x + h = n := by
    have hdiv1 : 1 ≤ n / M := by omega
    calc M * x + h
        = M * (n / M - 1 + 1) + n % M := by dsimp [x, h]; ring
      _ = M * (n / M) + n % M := by rw [Nat.sub_add_cancel hdiv1]
      _ = n := Nat.div_add_mod n M
  have hk3 : k + 3 ≤ h := by
    have hkm : k + 3 ≤ M := by
      dsimp [M]
      have hk4 : 4 ≤ k - 1 := by omega
      have h24 : 24 * (k - 1) ≤ 8 * (k - 1) * (18 * r + 3) := by nlinarith
      omega
    exact hkm.trans (Nat.le_add_right M (n % M))
  have hh_lt : h < 2 * M := by
    dsimp [h]
    have := Nat.mod_lt n hM_pos
    omega
  obtain ⟨H, hH_crit, hH_le⟩ :=
    exists_isChromaticCritical_order_le_edges (by omega : 4 ≤ k) hk3
  let t := H.edgeSet.ncard
  have ht_pos : 1 ≤ t := by
    by_contra ht0
    have htz : H.edgeSet.ncard = 0 := by omega
    have he_empty : H.edgeSet = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite H.edgeSet)).mp htz
    have hcol1 : H.Colorable 1 := colorable_one_iff.mpr (edgeSet_eq_empty.mp he_empty)
    have hle := hcol1.chromaticNumber_le
    rw [hH_crit.chromaticNumber_eq] at hle
    have hk1 : k ≤ 1 := Nat.cast_le.mp hle
    omega
  have htm_le : t * (6 * r + 3) ≤ x := by
    calc t * (6 * r + 3)
        ≤ (k - 2) * h * (6 * r + 3) := Nat.mul_le_mul_right _ hH_le
      _ ≤ (k - 2) * (2 * M) * (6 * r + 3) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh_lt.le)
      _ = 2 * (k - 2) * M * (6 * r + 3) := by ring
      _ ≤ x := by omega
  let xSeq : Fin t → ℕ := fun i ↦
    if i.val + 1 < t then 6 * r + 3 else x - (t - 1) * (6 * r + 3)
  have ht1_le : (t - 1) * (6 * r + 3) + (6 * r + 3) ≤ x := by
    have : (t - 1) * (6 * r + 3) + (6 * r + 3) = t * (6 * r + 3) := by
      have : t = (t - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.add_mul, Nat.one_mul]
    omega
  have hxSeq_ge : ∀ i : Fin t, 6 * r + 3 ≤ xSeq i := by
    intro i
    dsimp [xSeq]
    split_ifs <;> omega
  have hxSeq_sum : ∑ i : Fin t, xSeq i = x := by
    let last : Fin t := ⟨t - 1, by omega⟩
    rw [← Finset.add_sum_erase Finset.univ xSeq (Finset.mem_univ last)]
    have hlast : xSeq last = x - (t - 1) * (6 * r + 3) := by
      dsimp [xSeq, last]
      exact ite_eq_right_iff.mpr fun hlt ↦ by omega
    have herase : ∀ i ∈ Finset.univ.erase last, xSeq i = 6 * r + 3 := by
      intro i hi
      have hne : i ≠ last := (Finset.mem_erase.mp hi).1
      have hlt : i.val + 1 < t := by
        have hval_ne : i.val ≠ t - 1 := fun heq ↦ hne (Fin.ext heq)
        omega
      dsimp [xSeq]
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot
    rw [hlast, Finset.sum_congr rfl herase, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    omega
  let nSeq : Fin t → ℕ := fun i ↦ M * xSeq i + 1
  have hG : ∀ i : Fin t, ExistsKRGraphOrder k r (nSeq i) := by
    intro i
    have hn_i : M * (6 * r + 3) + 1 ≤ nSeq i :=
      Nat.add_le_add_right (Nat.mul_le_mul_left M (hxSeq_ge i)) 1
    have hmod_i : nSeq i ≡ 1 [MOD M] := by
      change (M * xSeq i + 1) % M = 1 % M
      rw [Nat.add_comm, Nat.add_mul_mod_self_left]
    exact existsKRGraphOrder_of_mod_eq hk hn_i hmod_i
  have hglue := existsKRGraphOrder_gluing (by omega : 4 ≤ k) (fun i ↦ by dsimp [nSeq]; omega) hG
    ⟨H, hH_crit, rfl⟩
  have horder_eq : h + ∑ i : Fin t, (nSeq i - 1) = n := by
    have hsub : ∀ i : Fin t, nSeq i - 1 = M * xSeq i := fun _ ↦ rfl
    simp only [hsub, ← Finset.mul_sum, hxSeq_sum]
    omega
  exact horder_eq ▸ hglue

private lemma threshold_le_mul_rpow_three {k r : ℕ} (hr : 1 ≤ r) :
    8 * (k - 1) * (18 * r + 3) *
        (16 * (k - 2) * (k - 1) * (18 * r + 3) * (6 * r + 3) + 2) ≤
      8 * (k - 1) * 21 * (16 * (k - 2) * (k - 1) * 21 * 9 + 2) * r ^ 3 := by
  have h18 : 18 * r + 3 ≤ 21 * r := by omega
  have h6 : 6 * r + 3 ≤ 9 * r := by omega
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  have hleft : 8 * (k - 1) * (18 * r + 3) ≤ 8 * (k - 1) * (21 * r) :=
    Nat.mul_le_mul_left _ h18
  have hright : 16 * (k - 2) * (k - 1) * (18 * r + 3) * (6 * r + 3) + 2 ≤
      (16 * (k - 2) * (k - 1) * 21 * 9 + 2) * r ^ 2 := by
    calc 16 * (k - 2) * (k - 1) * (18 * r + 3) * (6 * r + 3) + 2
        ≤ 16 * (k - 2) * (k - 1) * (21 * r) * (9 * r) + 2 * r ^ 2 :=
          Nat.add_le_add
            (Nat.mul_le_mul (Nat.mul_le_mul_left _ h18) h6) (by omega)
      _ = (16 * (k - 2) * (k - 1) * 21 * 9 + 2) * r ^ 2 := by ring
  calc 8 * (k - 1) * (18 * r + 3) *
        (16 * (k - 2) * (k - 1) * (18 * r + 3) * (6 * r + 3) + 2)
      ≤ (8 * (k - 1) * (21 * r)) * ((16 * (k - 2) * (k - 1) * 21 * 9 + 2) * r ^ 2) :=
        Nat.mul_le_mul hleft hright
    _ = 8 * (k - 1) * 21 * (16 * (k - 2) * (k - 1) * 21 * 9 + 2) * r ^ 3 := by ring

/-- Lower bound on the extremal function: for every fixed `k ≥ 5`, `n ^ (1 / 3) = O(f_k(n))` as
`n → ∞`, i.e., `f_k(n) = Ω(n ^ (1 / 3))`. -/
theorem rpow_one_third_isBigO_extremalEdgeCritCount {k : ℕ} (hk : 5 ≤ k) :
    (fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (extremalEdgeCritCount k n : ℝ) := by
  let A : ℕ := 8 * (k - 1) * 21 * (16 * (k - 2) * (k - 1) * 21 * 9 + 2)
  have hA_pos : 0 < A := by
    dsimp [A]
    have hk4 : 4 ≤ k - 1 := by omega
    positivity
  have hA_real_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA_pos
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * (A : ℝ) ^ (1 / 3 : ℝ), Filter.eventually_atTop.mpr ⟨8 * A, fun n hn ↦ ?_⟩⟩
  let x : ℝ := (n : ℝ) / (A : ℝ)
  have hx_ge : (8 : ℝ) ≤ x := by
    have h8A : (8 : ℝ) * (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact (le_div_iff₀ hA_real_pos).mpr h8A
  have hx_nn : 0 ≤ x := by linarith
  have hx_rpow_ge : (2 : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
    have h8_eq : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num,
        Real.rpow_one]
    calc (2 : ℝ) = (8 : ℝ) ^ (1 / 3 : ℝ) := h8_eq.symm
      _ ≤ x ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) hx_ge (by norm_num)
  let r : ℕ := Nat.floor (x ^ (1 / 3 : ℝ))
  have hr2 : 2 ≤ r := Nat.le_floor (by exact_mod_cast hx_rpow_ge)
  have hr1 : 1 ≤ r := by omega
  have hr_pow : (r : ℝ) ^ 3 ≤ x := by
    have hr_le : (r : ℝ) ≤ x ^ (1 / 3 : ℝ) := Nat.floor_le (Real.rpow_nonneg hx_nn _)
    have hr_pow3 : (r : ℝ) ^ (3 : ℕ) ≤ (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le 3
    have hcube : (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_nn]
      norm_num
    exact hr_pow3.trans_eq hcube
  have hArn : A * r ^ 3 ≤ n := by
    have hreal : ((A * r ^ 3 : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      rw [mul_comm]
      exact (le_div_iff₀ hA_real_pos).mp hr_pow
    exact_mod_cast hreal
  have hex : ExistsKRGraphOrder k r n :=
    existsKRGraphOrder_of_ge hk ((threshold_le_mul_rpow_three hr1).trans hArn)
  have hrf : r ≤ extremalEdgeCritCount k n :=
    le_extremalEdgeCritCount (by omega : 2 ≤ k) hr1 hex
  have hx_lt_2r : x ^ (1 / 3 : ℝ) < 2 * (r : ℝ) := by
    have hlt := Nat.lt_floor_add_one (x ^ (1 / 3 : ℝ))
    have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    linarith
  have hdiv_rpow : x ^ (1 / 3 : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) / (A : ℝ) ^ (1 / 3 : ℝ) :=
    Real.div_rpow (Nat.cast_nonneg n) hA_real_pos.le (1 / 3)
  have hA_rpow_pos : 0 < (A : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hA_real_pos _
  have hbound : (n : ℝ) ^ (1 / 3 : ℝ) ≤
      (2 * (A : ℝ) ^ (1 / 3 : ℝ)) * (extremalEdgeCritCount k n : ℝ) := by
    have h1 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (A : ℝ) ^ (1 / 3 : ℝ) * (2 * (r : ℝ)) := by
      rw [hdiv_rpow] at hx_lt_2r
      exact ((div_lt_iff₀ hA_rpow_pos).mp hx_lt_2r).le.trans_eq (mul_comm _ _)
    have h2 : (r : ℝ) ≤ (extremalEdgeCritCount k n : ℝ) := by exact_mod_cast hrf
    nlinarith [hA_rpow_pos.le]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hbound

/-- For every fixed `k ≥ 5`, the extremal function `f_k(n)` diverges to infinity as `n → ∞`. -/
theorem tendsto_extremalEdgeCritCount_atTop {k : ℕ} (hk : 5 ≤ k) :
    Filter.Tendsto (extremalEdgeCritCount k) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  let r := max 1 b
  refine ⟨8 * (k - 1) * (18 * r + 3) *
    (16 * (k - 2) * (k - 1) * (18 * r + 3) * (6 * r + 3) + 2), fun n hn ↦ ?_⟩
  have hrf : r ≤ extremalEdgeCritCount k n :=
    le_extremalEdgeCritCount (by omega : 2 ≤ k) (le_max_left 1 b) (existsKRGraphOrder_of_ge hk hn)
  exact (le_max_right 1 b).trans hrf

end AsymptoticLowerBound

end Papers.arxiv_2508_08703

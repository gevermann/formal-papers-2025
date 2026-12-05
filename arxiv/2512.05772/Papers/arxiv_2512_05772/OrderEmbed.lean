module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariami Gamsakhurdia, Matthias Baaz, Anela
   Lolic, "Skolemization and Decidability of the Bernays-Schoenfinkel Class in Goedel Logics",
   arXiv:2512.05772, https://arxiv.org/abs/2512.05772. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05772.Semantics
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Topology.Perfect

/-!
# Order Embeddings, Cantor Schemes in Perfect Sets, and Condition 3

This module develops the topological and order-theoretic machinery used in the proof of the
Baaz–Preining–Zach recursive enumerability theorem (`main.tex:663-674`):

## Main results

- `not_countable_of_isClosed_of_strictMono_rat`: any closed subset `W ⊆ [0, 1]` containing a
  strictly monotone image of `ℚ` is uncountable.
- `exists_cantor_in_perfect`: strictly lex-monotone continuous Cantor embedding `(ℕ → Bool) → P`
  into any nonempty perfect subset `P ⊆ [0, 1]`, sending `fun _ ↦ false` to `sInf P`.
- `uncountable_nhds_zero_iff_exists_perfect`: every neighborhood of `0` in a Gödel set `V` is
  uncountable if and only if `0` belongs to a perfect subset `P ⊆ V`.
- `not_literal_cond3_counterexample`: refutes the literal wording of condition 3 in
  `main.tex:668` ("every neighbourhood of `0` is in the perfect subset") via
  `V = [0, 1/2] ∪ {1}`.
- `exists_complete_embed_oddRat` / `exists_complete_embed_VStd`: every countable linear order `Q`
  with `⊥ < ⊤` embeds strictly monotonically into `{0, 1} ∪ OddRat ⊆ [0, 1]` preserving `⊥ ↦ 0`,
  `⊤ ↦ 1`, and all existing nonempty infima and suprema.
-/

public section

namespace Papers.arxiv_2512_05772

open Topology Filter

/-! ### Closed sets containing a copy of `ℚ` are uncountable -/

/-- Any closed subset `W ⊆ [0, 1]` admitting a strictly monotone map from `ℚ` is uncountable. -/
theorem not_countable_of_isClosed_of_strictMono_rat {W : Set ℝ} (hW : IsClosed W)
    (hbdd : W ⊆ Set.Icc (0 : ℝ) 1) (f : ℚ → ℝ) (hf : StrictMono f) (hfW : ∀ q, f q ∈ W) :
    ¬W.Countable := by
  let g : ℝ → ℝ := fun r ↦ sSup (f '' {q : ℚ | (q : ℝ) < r})
  have hg_mem : ∀ r : ℝ, g r ∈ W := by
    intro r
    obtain ⟨q₀, hq₀⟩ := exists_rat_lt r
    have hne : (f '' {q : ℚ | (q : ℝ) < r}).Nonempty := ⟨f q₀, q₀, hq₀, rfl⟩
    have hsub : f '' {q : ℚ | (q : ℝ) < r} ⊆ W := by
      rintro _ ⟨q, _, rfl⟩; exact hfW q
    have hba : BddAbove (f '' {q : ℚ | (q : ℝ) < r}) :=
      ⟨1, by rintro _ ⟨q, _, rfl⟩; exact (hbdd (hfW q)).2⟩
    have hcl : g r ∈ closure (f '' {q : ℚ | (q : ℝ) < r}) := csSup_mem_closure hne hba
    exact hW.closure_eq ▸ closure_mono hsub hcl
  have hg_strict : StrictMono g := by
    intro r₁ r₂ hr
    obtain ⟨q₁, hr1q1, hq1r2⟩ := exists_rat_btwn hr
    obtain ⟨q₂, hq1q2, hq2r2⟩ := exists_rat_btwn hq1r2
    have hq12 : q₁ < q₂ := by exact_mod_cast hq1q2
    obtain ⟨q₀, hq₀⟩ := exists_rat_lt r₁
    have hne1 : (f '' {q : ℚ | (q : ℝ) < r₁}).Nonempty := ⟨f q₀, q₀, hq₀, rfl⟩
    have hle1 : g r₁ ≤ f q₁ := by
      refine csSup_le hne1 ?_
      rintro _ ⟨q, hq, rfl⟩
      have hqq1 : q < q₁ := by exact_mod_cast lt_trans hq hr1q1
      exact le_of_lt (hf hqq1)
    have hba2 : BddAbove (f '' {q : ℚ | (q : ℝ) < r₂}) :=
      ⟨1, by rintro _ ⟨q, _, rfl⟩; exact (hbdd (hfW q)).2⟩
    have hle2 : f q₂ ≤ g r₂ := le_csSup hba2 ⟨q₂, hq2r2, rfl⟩
    exact lt_of_le_of_lt hle1 (lt_of_lt_of_le (hf hq12) hle2)
  intro hWc
  have : Countable W := hWc.to_subtype
  have : Countable ℝ :=
    Function.Injective.countable (f := fun r : ℝ ↦ (⟨g r, hg_mem r⟩ : W)) fun a b h ↦
      hg_strict.injective (congrArg Subtype.val h)
  exact Cardinal.not_countable_real (Set.to_countable Set.univ)

/-! ### Monotone Cantor embedding into any nonempty perfect subset of `[0, 1]` -/

section CantorInPerfect

private structure PerfCell (P : Set ℝ) (n : ℕ) where
  set : Set ℝ
  perfect : Perfect set
  nonempty : set.Nonempty
  subset : set ⊆ P
  diam_le : ∀ x ∈ set, ∀ y ∈ set, dist x y ≤ (1 / 2 : ℝ) ^ n

private theorem perfCell_bddBelow {P : Set ℝ} {n : ℕ} (hPsub : P ⊆ Set.Icc (0 : ℝ) 1)
    (C : PerfCell P n) : BddBelow C.set :=
  ⟨0, fun _ hx ↦ (hPsub (C.subset hx)).1⟩

private theorem perfCell_sInf_mem {P : Set ℝ} {n : ℕ} (hPsub : P ⊆ Set.Icc (0 : ℝ) 1)
    (C : PerfCell P n) : sInf C.set ∈ C.set :=
  C.perfect.closed.csInf_mem C.nonempty (perfCell_bddBelow hPsub C)

private theorem perfCell_split {P : Set ℝ} {n : ℕ} (hPsub : P ⊆ Set.Icc (0 : ℝ) 1)
    (C : PerfCell P n) :
    ∃ L R : PerfCell P (n + 1),
      L.set ⊆ C.set ∧ R.set ⊆ C.set ∧ sInf C.set ∈ L.set ∧
        ∀ x ∈ L.set, ∀ y ∈ R.set, x < y := by
  set x₀ := sInf C.set
  have hx₀ : x₀ ∈ C.set := perfCell_sInf_mem hPsub C
  obtain ⟨x₁, ⟨_, hx₁C⟩, hne⟩ :=
    preperfect_iff_nhds.mp C.perfect.acc x₀ hx₀ Set.univ Filter.univ_mem
  have hx₀_le_x₁ : x₀ ≤ x₁ := csInf_le (perfCell_bddBelow hPsub C) hx₁C
  have hx₀_lt_x₁ : x₀ < x₁ := lt_of_le_of_ne hx₀_le_x₁ hne.symm
  let m₁ := x₀ + (x₁ - x₀) / 3
  let m₂ := x₀ + 2 * (x₁ - x₀) / 3
  let r := (1 / 2 : ℝ) ^ (n + 2)
  have hr : 0 < r := by positivity
  have hm1 : x₀ < m₁ := by dsimp only [m₁]; linarith
  have hm12 : m₁ < m₂ := by dsimp only [m₁, m₂]; linarith
  have hm2 : m₂ < x₁ := by dsimp only [m₂]; linarith
  set UL : Set ℝ := Set.Iio m₁ ∩ Metric.ball x₀ r
  set UR : Set ℝ := Set.Ioi m₂ ∩ Metric.ball x₁ r
  have hUL_open : IsOpen UL := isOpen_Iio.inter Metric.isOpen_ball
  have hUR_open : IsOpen UR := isOpen_Ioi.inter Metric.isOpen_ball
  have hx₀_UL : x₀ ∈ UL := ⟨hm1, Metric.mem_ball_self hr⟩
  have hx₁_UR : x₁ ∈ UR := ⟨hm2, Metric.mem_ball_self hr⟩
  have hL_perf := C.perfect.closure_nhds_inter x₀ hx₀ hx₀_UL hUL_open
  have hR_perf := C.perfect.closure_nhds_inter x₁ hx₁C hx₁_UR hUR_open
  set Lset := closure (UL ∩ C.set)
  set Rset := closure (UR ∩ C.set)
  have hLsub : Lset ⊆ C.set := closure_minimal Set.inter_subset_right C.perfect.closed
  have hRsub : Rset ⊆ C.set := closure_minimal Set.inter_subset_right C.perfect.closed
  have hL_ball : Lset ⊆ Metric.closedBall x₀ r :=
    closure_minimal (fun x hx ↦ Metric.ball_subset_closedBall hx.1.2) Metric.isClosed_closedBall
  have hR_ball : Rset ⊆ Metric.closedBall x₁ r :=
    closure_minimal (fun x hx ↦ Metric.ball_subset_closedBall hx.1.2) Metric.isClosed_closedBall
  have hL_ic : Lset ⊆ Set.Iic m₁ :=
    closure_minimal (fun x hx ↦ le_of_lt hx.1.1) isClosed_Iic
  have hR_ic : Rset ⊆ Set.Ici m₂ :=
    closure_minimal (fun x hx ↦ le_of_lt hx.1.1) isClosed_Ici
  have h2r : r + r = (1 / 2 : ℝ) ^ (n + 1) := by
    simp only [r, pow_succ]
    ring
  refine ⟨⟨Lset, hL_perf.1, hL_perf.2, hLsub.trans C.subset, fun x hx y hy ↦ ?_⟩,
    ⟨Rset, hR_perf.1, hR_perf.2, hRsub.trans C.subset, fun x hx y hy ↦ ?_⟩,
    hLsub, hRsub, subset_closure ⟨hx₀_UL, hx₀⟩, fun x hx y hy ↦ ?_⟩
  · have hx' : dist x x₀ ≤ r := Metric.mem_closedBall.mp (hL_ball hx)
    have hy' : dist y x₀ ≤ r := Metric.mem_closedBall.mp (hL_ball hy)
    calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle x x₀ y
      _ = dist x x₀ + dist y x₀ := by rw [dist_comm x₀ y]
      _ ≤ r + r := add_le_add hx' hy'
      _ = (1 / 2 : ℝ) ^ (n + 1) := h2r
  · have hx' : dist x x₁ ≤ r := Metric.mem_closedBall.mp (hR_ball hx)
    have hy' : dist y x₁ ≤ r := Metric.mem_closedBall.mp (hR_ball hy)
    calc dist x y ≤ dist x x₁ + dist x₁ y := dist_triangle x x₁ y
      _ = dist x x₁ + dist y x₁ := by rw [dist_comm x₁ y]
      _ ≤ r + r := add_le_add hx' hy'
      _ = (1 / 2 : ℝ) ^ (n + 1) := h2r
  · exact lt_of_le_of_lt (hL_ic hx) (lt_of_lt_of_le hm12 (hR_ic hy))

/-- Strictly lex-monotone, uniformly continuous Cantor embedding `(ℕ → Bool) → P` into any
nonempty perfect subset `P ⊆ [0, 1]`, mapping the all-`false` sequence to `sInf P`. -/
theorem exists_cantor_in_perfect {P : Set ℝ} (hP : Perfect P) (hne : P.Nonempty)
    (hPsub : P ⊆ Set.Icc (0 : ℝ) 1) :
    ∃ γ : (ℕ → Bool) → ℝ,
      (∀ s, γ s ∈ P) ∧
      γ (fun _ ↦ false) = sInf P ∧
      (∀ {n : ℕ} {s t : ℕ → Bool},
        (∀ k < n, s k = t k) → s n = false → t n = true → γ s < γ t) ∧
      (∀ {n : ℕ} {s t : ℕ → Bool},
        (∀ k < n, s k = t k) → |γ s - γ t| ≤ (1 / 2 : ℝ) ^ n) := by
  let root : PerfCell P 0 :=
    { set := P
      perfect := hP
      nonempty := hne
      subset := Set.Subset.rfl
      diam_le := fun x hx y hy ↦ by
        rw [Real.dist_eq, pow_zero]
        have hx' := hPsub hx
        have hy' := hPsub hy
        rw [abs_le]
        constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2] }
  let splitL : ∀ {n : ℕ}, PerfCell P n → PerfCell P (n + 1) :=
    fun C ↦ Classical.choose (perfCell_split hPsub C)
  let splitR : ∀ {n : ℕ}, PerfCell P n → PerfCell P (n + 1) :=
    fun C ↦ Classical.choose (Classical.choose_spec (perfCell_split hPsub C))
  have hsplit : ∀ {n : ℕ} (C : PerfCell P n),
      (splitL C).set ⊆ C.set ∧ (splitR C).set ⊆ C.set ∧ sInf C.set ∈ (splitL C).set ∧
        ∀ x ∈ (splitL C).set, ∀ y ∈ (splitR C).set, x < y :=
    fun C ↦ Classical.choose_spec (Classical.choose_spec (perfCell_split hPsub C))
  let cell : (ℕ → Bool) → (n : ℕ) → PerfCell P n := fun s n ↦
    Nat.rec root (fun k C ↦ if s k then splitR C else splitL C) n
  have hcell_succ : ∀ s n,
      cell s (n + 1) = if s n then splitR (cell s n) else splitL (cell s n) :=
    fun _ _ ↦ rfl
  have hcell_eq : ∀ {s t : ℕ → Bool} {n : ℕ}, (∀ k < n, s k = t k) → cell s n = cell t n := by
    intro s t n h
    induction n with
    | zero => rfl
    | succ n ih =>
      have hprev := ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
      have hsn := h n (Nat.lt_succ_self n)
      simp only [hcell_succ, hprev, hsn]
  have hinter_ne : ∀ s : ℕ → Bool, (⋂ n : ℕ, (cell s n).set).Nonempty := by
    intro s
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ (cell s n).set) ?_ ?_ ?_ ?_
    · intro n
      rw [hcell_succ]
      split_ifs
      · exact (hsplit (cell s n)).2.1
      · exact (hsplit (cell s n)).1
    · intro n; exact (cell s n).nonempty
    · exact isCompact_Icc.of_isClosed_subset (cell s 0).perfect.closed
        ((cell s 0).subset.trans hPsub)
    · intro n; exact (cell s n).perfect.closed
  let γ : (ℕ → Bool) → ℝ := fun s ↦ Classical.choose (hinter_ne s)
  have hγ_mem : ∀ s n, γ s ∈ (cell s n).set :=
    fun s n ↦ Set.mem_iInter.mp (Classical.choose_spec (hinter_ne s)) n
  refine ⟨γ, fun s ↦ (cell s 0).subset (hγ_mem s 0), ?_, ?_, ?_⟩
  · have hinf_mem : ∀ n : ℕ, sInf P ∈ (cell (fun _ ↦ false) n).set := by
      intro n
      induction n with
      | zero => exact perfCell_sInf_mem hPsub root
      | succ n ih =>
        have hstep : (cell (fun _ ↦ false) (n + 1)).set =
            (splitL (cell (fun _ ↦ false) n)).set := by
          rw [hcell_succ (fun _ ↦ false) n]
          simp
        rw [hstep]
        have hEq : sInf (cell (fun _ ↦ false) n).set = sInf P := by
          apply le_antisymm
          · exact csInf_le (perfCell_bddBelow hPsub _) ih
          · exact le_csInf (cell (fun _ ↦ false) n).nonempty fun x hx ↦
              csInf_le (perfCell_bddBelow hPsub root) ((cell (fun _ ↦ false) n).subset hx)
        rw [← hEq]
        exact (hsplit _).2.2.1
    by_contra hne_val
    have hpos : 0 < dist (γ (fun _ ↦ false)) (sInf P) := dist_pos.mpr hne_val
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
    have hle := (cell (fun _ ↦ false) n).diam_le _ (hγ_mem _ n) _ (hinf_mem n)
    linarith
  · intro n s t hpre hs ht
    have hcn : cell s n = cell t n := hcell_eq hpre
    have hs_mem : γ s ∈ (splitL (cell s n)).set := by
      have h := hγ_mem s (n + 1)
      rw [hcell_succ, hs] at h
      simpa using h
    have ht_mem : γ t ∈ (splitR (cell s n)).set := by
      have h := hγ_mem t (n + 1)
      rw [hcell_succ, ht, ← hcn] at h
      simpa using h
    exact (hsplit (cell s n)).2.2.2 _ hs_mem _ ht_mem
  · intro n s t hpre
    have hcn : cell s n = cell t n := hcell_eq hpre
    have hs_mem : γ s ∈ (cell s n).set := hγ_mem s n
    have ht_mem : γ t ∈ (cell s n).set := hcn ▸ hγ_mem t n
    simpa [Real.dist_eq] using (cell s n).diam_le _ hs_mem _ ht_mem

private theorem not_countable_nat_bool : ¬Countable (ℕ → Bool) := by
  intro h
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
  let diag : ℕ → Bool := fun n ↦ !(e n n)
  obtain ⟨k, hk⟩ := he diag
  have hkk : e k k = !(e k k) := congrFun hk k
  cases hval : e k k <;> simp [hval] at hkk

private theorem not_countable_of_perfect_nonempty {P : Set ℝ} (hP : Perfect P) (hne : P.Nonempty)
    (hPsub : P ⊆ Set.Icc (0 : ℝ) 1) : ¬P.Countable := by
  obtain ⟨γ, hγP, _, hγlt, _⟩ := exists_cantor_in_perfect hP hne hPsub
  have hinj : Function.Injective γ := by
    intro s t hst
    by_contra hne_st
    have hex : ∃ n, s n ≠ t n := by
      by_contra hall; push Not at hall; exact hne_st (funext hall)
    classical
    let n := Nat.find hex
    have hpre : ∀ k < n, s k = t k := fun k hk ↦ by
      by_contra hkn; exact Nat.find_min hex hk hkn
    have hdiff : s n ≠ t n := Nat.find_spec hex
    cases hs : s n <;> cases ht : t n
    · exact hdiff (hs.trans ht.symm)
    · exact ne_of_lt (hγlt hpre hs ht) hst
    · exact ne_of_gt (hγlt (fun k hk ↦ (hpre k hk).symm) ht hs) hst
    · exact hdiff (hs.trans ht.symm)
  intro hPc
  have : Countable P := hPc.to_subtype
  exact not_countable_nat_bool
    (Function.Injective.countable (f := fun s ↦ (⟨γ s, hγP s⟩ : P)) fun a b h ↦
      hinj (congrArg Subtype.val h))

end CantorInPerfect

/-! ### Condition 3 characterization and counterexample to literal wording (`main.tex:668`) -/

/-- Every neighborhood of `0` in `V` is uncountable iff `0` lies in a perfect subset `P ⊆ V`. -/
theorem uncountable_nhds_zero_iff_exists_perfect (V : GoedelSet) :
    (∀ U ∈ 𝓝 (0 : ℝ), ¬(U ∩ V.carrier).Countable) ↔
      ∃ P ⊆ V.carrier, Perfect P ∧ (0 : ℝ) ∈ P := by
  constructor
  · intro hunc
    rcases exists_countable_union_perfect_of_isClosed V.isClosed with ⟨C, P, hC, hP, hEq⟩
    have hPV : P ⊆ V.carrier := by rw [hEq]; exact Set.subset_union_right
    refine ⟨P, hPV, hP, ?_⟩
    by_contra h0P
    have hnhds : Pᶜ ∈ 𝓝 (0 : ℝ) := hP.closed.isOpen_compl.mem_nhds h0P
    have hsub : Pᶜ ∩ V.carrier ⊆ C := by
      rintro x ⟨hxP, hxV⟩
      rw [hEq] at hxV
      rcases hxV with hxC | hxP'
      · exact hxC
      · exact False.elim (hxP hxP')
    exact hunc Pᶜ hnhds (hC.mono hsub)
  · rintro ⟨P, hPV, hP, h0P⟩ U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    have hperf := hP.closure_nhds_inter 0 h0P
      (Metric.mem_ball_self (half_pos hε)) Metric.isOpen_ball
    set Q := closure (Metric.ball (0 : ℝ) (ε / 2) ∩ P)
    have hQsub : Q ⊆ U ∩ V.carrier := by
      have h1 : Metric.ball (0 : ℝ) (ε / 2) ∩ P ⊆
          Metric.closedBall (0 : ℝ) (ε / 2) ∩ V.carrier :=
        Set.inter_subset_inter Metric.ball_subset_closedBall hPV
      refine (closure_minimal h1 (Metric.isClosed_closedBall.inter V.isClosed)).trans ?_
      refine Set.inter_subset_inter (fun x hx ↦ hball ?_) Set.Subset.rfl
      rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at hx
      linarith
    have hQIcc : Q ⊆ Set.Icc (0 : ℝ) 1 :=
      (hQsub.trans Set.inter_subset_right).trans V.subset_Icc
    intro hcount
    exact not_countable_of_perfect_nonempty hperf.1 hperf.2 hQIcc (hcount.mono hQsub)

/-- Counterexample Gödel set `V = [0, 1/2] ∪ {1}` refuting the literal wording of condition 3 in
`main.tex:668` ("every neighbourhood of `0` is in the perfect subset"): every neighborhood of `0`
in `V` is uncountable and `0` lies in the perfect subset `[0, 1/2] ⊆ V`, yet `1` is isolated in
`V`, so no perfect subset `P ⊆ V` contains the open neighborhood `Set.univ ∩ V` of `0`. -/
theorem not_literal_cond3_counterexample :
    ∃ V : GoedelSet,
      ¬V.carrier.Countable ∧
      (∀ U ∈ 𝓝 (0 : ℝ), ¬(U ∩ V.carrier).Countable) ∧
      (∃ P ⊆ V.carrier, Perfect P ∧ (0 : ℝ) ∈ P) ∧
      ¬∃ P ⊆ V.carrier, Perfect P ∧ ∀ U ∈ 𝓝 (0 : ℝ), U ∩ V.carrier ⊆ P := by
  let V : GoedelSet :=
    { carrier := Set.Icc (0 : ℝ) (1 / 2) ∪ {1}
      subset_Icc := by
        rintro x (⟨h0, h1⟩ | rfl)
        · exact ⟨h0, by linarith⟩
        · exact ⟨by norm_num, le_rfl⟩
      zero_mem := Or.inl ⟨le_rfl, by norm_num⟩
      one_mem := Or.inr rfl
      isClosed := isClosed_Icc.union isClosed_singleton }
  have hP_perf : Perfect (Set.Icc (0 : ℝ) (1 / 2)) := by
    have hpre : Preperfect (Set.Icc (0 : ℝ) (1 / 2)) :=
      isPreconnected_Icc.preperfect_of_nontrivial
        ⟨0, ⟨le_rfl, by norm_num⟩, 1 / 2, ⟨by norm_num, le_rfl⟩, by norm_num⟩
    exact ⟨isClosed_Icc, hpre⟩
  have hP_sub : Set.Icc (0 : ℝ) (1 / 2) ⊆ V.carrier := Set.subset_union_left
  have h0P : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have hcond3 : ∀ U ∈ 𝓝 (0 : ℝ), ¬(U ∩ V.carrier).Countable :=
    (uncountable_nhds_zero_iff_exists_perfect V).mpr ⟨_, hP_sub, hP_perf, h0P⟩
  refine ⟨V, fun hc ↦ hcond3 Set.univ Filter.univ_mem (by simpa using hc),
    hcond3, ⟨_, hP_sub, hP_perf, h0P⟩, ?_⟩
  rintro ⟨P, hPV, hP, hall⟩
  have h1P : (1 : ℝ) ∈ P := hall Set.univ Filter.univ_mem ⟨trivial, V.one_mem⟩
  obtain ⟨y, ⟨hy_ball, hyP⟩, hyne⟩ := preperfect_iff_nhds.mp hP.acc 1 h1P
    (Metric.ball (1 : ℝ) (1 / 4)) (Metric.ball_mem_nhds 1 (by norm_num))
  rcases hPV hyP with ⟨_, hy_le⟩ | rfl
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy_ball
    linarith
  · exact hyne rfl

/-! ### Odd-denominator rationals, binary expansions, and dense-gap filling -/

section OddRatAndDenseFill

/-- Rationals strictly in `(0, 1)` with odd reduced denominator (disjoint from dyadics). -/
abbrev OddRat := { q : ℚ // (0 : ℚ) < q ∧ q < 1 ∧ Odd q.den }

private theorem exists_oddRat_btwn {a b : ℚ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∃ q : OddRat, a < q.1 ∧ q.1 < b := by
  have hpos : (0 : ℚ) < b - a := sub_pos.mpr hab
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / (b - a))
  have h3gt : (n : ℚ) < (3 : ℚ) ^ n := by
    have hnat : n < 3 ^ n := by
      cases n with
      | zero => norm_num
      | succ k =>
        exact lt_trans Nat.lt_two_pow_self
          (Nat.pow_lt_pow_left (by norm_num : 2 < 3) (Nat.succ_ne_zero k))
    exact_mod_cast hnat
  have h3n_pos : (0 : ℚ) < (3 : ℚ) ^ n := by positivity
  have hgap : (2 : ℚ) < (b - a) * (3 : ℚ) ^ n := by
    have h1 : 2 / (b - a) < (3 : ℚ) ^ n := lt_trans hn h3gt
    have h2 := (div_lt_iff₀ hpos).mp h1
    linarith
  set m : ℤ := ⌊a * (3 : ℚ) ^ n⌋ + 1
  have hm_gt : a * (3 : ℚ) ^ n < (m : ℚ) := by
    simp only [m, Int.cast_add, Int.cast_one]
    exact Int.lt_floor_add_one _
  have hm_le : (m : ℚ) ≤ a * (3 : ℚ) ^ n + 1 := by
    simp only [m, Int.cast_add, Int.cast_one]
    linarith [Int.floor_le (a * (3 : ℚ) ^ n)]
  have hm_lt : (m : ℚ) < b * (3 : ℚ) ^ n := by linarith
  let q : ℚ := (m : ℚ) / ((3 : ℕ) ^ n : ℕ)
  have hq_cast : q = (m : ℚ) / (3 : ℚ) ^ n := by simp [q]
  have haq : a < q := by rw [hq_cast, lt_div_iff₀ h3n_pos]; exact hm_gt
  have hqb : q < b := by rw [hq_cast, div_lt_iff₀ h3n_pos]; exact hm_lt
  have hden_dvd : q.den ∣ 3 ^ n := by
    have hq_eq : q = Rat.divInt m ((3 ^ n : ℕ) : ℤ) := by
      simp [q, Rat.divInt_eq_div]
    rw [hq_eq]
    exact_mod_cast Rat.den_dvd m (3 ^ n)
  have hodd3 : Odd (3 ^ n) := Odd.pow (by decide : Odd 3)
  have hodd : Odd q.den := hodd3.of_dvd_nat hden_dvd
  exact ⟨⟨q, lt_of_le_of_lt ha haq, lt_of_lt_of_le hqb hb, hodd⟩, haq, hqb⟩

private instance : Nonempty OddRat :=
  ⟨⟨mkRat 1 3, by decide, by decide, by decide⟩⟩

private instance : DenselyOrdered OddRat where
  dense a b hab := by
    obtain ⟨q, haq, hqb⟩ := exists_oddRat_btwn (le_of_lt a.2.1) (le_of_lt b.2.2.1) hab
    exact ⟨q, haq, hqb⟩

private instance : NoMinOrder OddRat where
  exists_lt a := by
    obtain ⟨q, _, hqa⟩ := exists_oddRat_btwn le_rfl (le_of_lt a.2.2.1) a.2.1
    exact ⟨q, hqa⟩

private instance : NoMaxOrder OddRat where
  exists_gt a := by
    obtain ⟨q, haq, _⟩ := exists_oddRat_btwn (le_of_lt a.2.1) le_rfl a.2.2.1
    exact ⟨q, haq⟩

/-- Canonical binary digit sequence of an odd-denominator rational in `(0, 1)`. -/
def dyadicSeq (q : OddRat) (n : ℕ) : Bool :=
  decide (⌊(2 : ℚ) ^ (n + 1) * q.1⌋ % 2 = 1)

private theorem floor_two_pow_succ (q : OddRat) (n : ℕ) :
    ⌊(2 : ℚ) ^ (n + 1) * q.1⌋ =
      2 * ⌊(2 : ℚ) ^ n * q.1⌋ + if dyadicSeq q n then 1 else 0 := by
  set x : ℚ := (2 : ℚ) ^ n * q.1
  have h2x : (2 : ℚ) ^ (n + 1) * q.1 = 2 * x := by simp only [x, pow_succ]; ring
  rw [h2x]
  have hlo : (2 * ⌊x⌋ : ℤ) ≤ ⌊2 * x⌋ := by
    refine Int.le_floor.mpr ?_
    push_cast
    linarith [Int.floor_le x]
  have hhi : ⌊2 * x⌋ < 2 * ⌊x⌋ + 2 := by
    refine Int.floor_lt.mpr ?_
    push_cast
    linarith [Int.lt_floor_add_one x]
  have hcases : ⌊2 * x⌋ = 2 * ⌊x⌋ ∨ ⌊2 * x⌋ = 2 * ⌊x⌋ + 1 := by omega
  rcases hcases with h | h
  · have hmod : ⌊(2 : ℚ) ^ (n + 1) * q.1⌋ % 2 = 0 := by rw [h2x, h]; omega
    simp [dyadicSeq, hmod, h]
  · have hmod : ⌊(2 : ℚ) ^ (n + 1) * q.1⌋ % 2 = 1 := by rw [h2x, h]; omega
    simp [dyadicSeq, hmod, h]

private theorem floor_eq_of_dyadicSeq_eq {q₁ q₂ : OddRat} {n : ℕ}
    (h : ∀ k < n, dyadicSeq q₁ k = dyadicSeq q₂ k) :
    ⌊(2 : ℚ) ^ n * q₁.1⌋ = ⌊(2 : ℚ) ^ n * q₂.1⌋ := by
  induction n with
  | zero =>
    have h1 : ⌊(2 : ℚ) ^ 0 * q₁.1⌋ = 0 := by
      rw [pow_zero, one_mul, Int.floor_eq_zero_iff]
      exact ⟨le_of_lt q₁.2.1, q₁.2.2.1⟩
    have h2 : ⌊(2 : ℚ) ^ 0 * q₂.1⌋ = 0 := by
      rw [pow_zero, one_mul, Int.floor_eq_zero_iff]
      exact ⟨le_of_lt q₂.2.1, q₂.2.2.1⟩
    rw [h1, h2]
  | succ n ih =>
    rw [floor_two_pow_succ q₁ n, floor_two_pow_succ q₂ n,
      ih (fun k hk ↦ h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem dyadicSeq_strictLex {q₁ q₂ : OddRat} (h : q₁ < q₂) :
    ∃ n : ℕ, (∀ k < n, dyadicSeq q₁ k = dyadicSeq q₂ k) ∧
      dyadicSeq q₁ n = false ∧ dyadicSeq q₂ n = true := by
  have hdiff : (0 : ℚ) < q₂.1 - q₁.1 := sub_pos.mpr h
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (q₂.1 - q₁.1))
  have h2m : (m : ℚ) < (2 : ℚ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
  have hgap : (1 : ℚ) < (2 : ℚ) ^ m * (q₂.1 - q₁.1) := by
    have h1 := lt_trans hm h2m
    have h2 := (div_lt_iff₀ hdiff).mp h1
    linarith
  have hne_m : ⌊(2 : ℚ) ^ m * q₁.1⌋ ≠ ⌊(2 : ℚ) ^ m * q₂.1⌋ := by
    intro heq
    have h1 : (2 : ℚ) ^ m * q₁.1 < (⌊(2 : ℚ) ^ m * q₁.1⌋ : ℚ) + 1 := Int.lt_floor_add_one _
    have h2 : (⌊(2 : ℚ) ^ m * q₂.1⌋ : ℚ) ≤ (2 : ℚ) ^ m * q₂.1 := Int.floor_le _
    have h3 : (⌊(2 : ℚ) ^ m * q₁.1⌋ : ℚ) ≤ (2 : ℚ) ^ m * q₁.1 := Int.floor_le _
    have h4 : (2 : ℚ) ^ m * q₂.1 < (⌊(2 : ℚ) ^ m * q₂.1⌋ : ℚ) + 1 := Int.lt_floor_add_one _
    rw [heq] at h1 h3
    linarith
  have hex : ∃ k, dyadicSeq q₁ k ≠ dyadicSeq q₂ k := by
    by_contra hall
    push Not at hall
    exact hne_m (floor_eq_of_dyadicSeq_eq fun k _ ↦ hall k)
  classical
  let n := Nat.find hex
  have hpre : ∀ k < n, dyadicSeq q₁ k = dyadicSeq q₂ k := fun k hk ↦ by
    by_contra hkn; exact Nat.find_min hex hk hkn
  have hndiff : dyadicSeq q₁ n ≠ dyadicSeq q₂ n := Nat.find_spec hex
  have hfn : ⌊(2 : ℚ) ^ n * q₁.1⌋ = ⌊(2 : ℚ) ^ n * q₂.1⌋ := floor_eq_of_dyadicSeq_eq hpre
  have hle : ⌊(2 : ℚ) ^ (n + 1) * q₁.1⌋ ≤ ⌊(2 : ℚ) ^ (n + 1) * q₂.1⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_left (le_of_lt h) (by positivity))
  rw [floor_two_pow_succ q₁ n, floor_two_pow_succ q₂ n, hfn] at hle
  cases hb1 : dyadicSeq q₁ n <;> cases hb2 : dyadicSeq q₂ n
  · exact False.elim (hndiff (hb1.trans hb2.symm))
  · exact ⟨n, hpre, hb1, hb2⟩
  · simp [hb1, hb2] at hle
  · exact False.elim (hndiff (hb1.trans hb2.symm))

private theorem two_pow_mul_ne_int (q : OddRat) (N : ℕ) (z : ℤ) :
    (2 : ℚ) ^ N * q.1 ≠ (z : ℚ) := by
  intro heq
  have hq_eq : q.1 = Rat.divInt z ((2 ^ N : ℕ) : ℤ) := by
    have hpos : (2 : ℚ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast hpos)]
    push_cast
    linarith
  have hdvd : q.1.den ∣ 2 ^ N := by
    rw [hq_eq]
    exact_mod_cast Rat.den_dvd z (2 ^ N)
  have hden_ne_one : q.1.den ≠ 1 := by
    intro h1
    have hint : q.1 = (q.1.num : ℚ) := by
      have := q.1.num_div_den
      rw [h1] at this
      simpa using this.symm
    have h0 : (0 : ℤ) < q.1.num := by exact_mod_cast (hint ▸ q.2.1)
    have hlt1 : q.1.num < 1 := by exact_mod_cast (hint ▸ q.2.2.1)
    omega
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hden_ne_one
  have hp_dvd2 : p ∣ 2 ^ N := hp_dvd.trans hdvd
  have hp_eq2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp
    (hp_prime.dvd_of_dvd_pow hp_dvd2)
  rw [hp_eq2] at hp_dvd
  rcases q.2.2.2 with ⟨k, hk⟩
  rcases hp_dvd with ⟨m, hm⟩
  omega

theorem dyadicSeq_continuous_at (q₀ : OddRat) (N : ℕ) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ q : OddRat, |q.1 - q₀.1| < δ →
      ∀ k < N, dyadicSeq q k = dyadicSeq q₀ k := by
  set z : ℤ := ⌊(2 : ℚ) ^ N * q₀.1⌋
  have hgt : (z : ℚ) < (2 : ℚ) ^ N * q₀.1 :=
    lt_of_le_of_ne (Int.floor_le _) (Ne.symm (two_pow_mul_ne_int q₀ N z))
  have hlt : (2 : ℚ) ^ N * q₀.1 < (z : ℚ) + 1 := Int.lt_floor_add_one _
  have h2N : (0 : ℚ) < (2 : ℚ) ^ N := by positivity
  set δ : ℚ := min (q₀.1 - (z : ℚ) / (2 : ℚ) ^ N) (((z : ℚ) + 1) / (2 : ℚ) ^ N - q₀.1)
  have hδ : 0 < δ := by
    refine lt_min ?_ ?_
    · rw [sub_pos, div_lt_iff₀ h2N]; linarith
    · rw [sub_pos, lt_div_iff₀ h2N]; linarith
  refine ⟨δ, hδ, fun q hq ↦ ?_⟩
  have hq_lo : (z : ℚ) < (2 : ℚ) ^ N * q.1 := by
    have h1 : q₀.1 - q.1 < q₀.1 - (z : ℚ) / (2 : ℚ) ^ N :=
      lt_of_lt_of_le (by rw [abs_lt] at hq; linarith) (min_le_left _ _)
    have h2 : (z : ℚ) / (2 : ℚ) ^ N < q.1 := by linarith
    have := (div_lt_iff₀ h2N).mp h2
    linarith
  have hq_hi : (2 : ℚ) ^ N * q.1 < (z : ℚ) + 1 := by
    have h1 : q.1 - q₀.1 < ((z : ℚ) + 1) / (2 : ℚ) ^ N - q₀.1 :=
      lt_of_lt_of_le (by rw [abs_lt] at hq; linarith) (min_le_right _ _)
    have h2 : q.1 < ((z : ℚ) + 1) / (2 : ℚ) ^ N := by linarith
    have := (lt_div_iff₀ h2N).mp h2
    linarith
  have hflN : ⌊(2 : ℚ) ^ N * q.1⌋ = ⌊(2 : ℚ) ^ N * q₀.1⌋ :=
    Int.floor_eq_iff.mpr ⟨le_of_lt hq_lo, hq_hi⟩
  have hfl_step : ∀ d k : ℕ, k + d = N → ⌊(2 : ℚ) ^ k * q.1⌋ = ⌊(2 : ℚ) ^ k * q₀.1⌋ := by
    intro d
    induction d with
    | zero => intro k hk; rw [Nat.add_zero] at hk; subst hk; exact hflN
    | succ d ih =>
      intro k hk
      have hstep : ⌊(2 : ℚ) ^ (k + 1) * q.1⌋ = ⌊(2 : ℚ) ^ (k + 1) * q₀.1⌋ :=
        ih (k + 1) (by omega)
      rw [floor_two_pow_succ q k, floor_two_pow_succ q₀ k] at hstep
      have hdiv : ∀ (a : ℤ) (b : Bool), (2 * a + if b then 1 else 0) / 2 = a := by
        intro a b; cases b <;> omega
      have := congrArg (· / 2) hstep
      rw [hdiv, hdiv] at this
      exact this
  intro k hk
  have h1 := hfl_step (N - (k + 1)) (k + 1) (by omega)
  simp only [dyadicSeq, h1]

theorem dyadicSeq_near_zero (N : ℕ) {q : OddRat} (hq : q.1 < (1 / 2 : ℚ) ^ N) :
    ∀ k < N, dyadicSeq q k = false := by
  intro k hk
  have hle : (2 : ℚ) ^ (k + 1) ≤ (2 : ℚ) ^ N :=
    pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hk
  have hlt1 : (2 : ℚ) ^ (k + 1) * q.1 < 1 := by
    have h1 : (2 : ℚ) ^ N * q.1 < 1 := by
      have h2 := mul_lt_mul_of_pos_left hq (by positivity : (0 : ℚ) < (2 : ℚ) ^ N)
      rw [one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero N (by norm_num))] at h2
      exact h2
    calc (2 : ℚ) ^ (k + 1) * q.1 ≤ (2 : ℚ) ^ N * q.1 :=
          mul_le_mul_of_nonneg_right hle (le_of_lt q.2.1)
      _ < 1 := h1
  have hfl : ⌊(2 : ℚ) ^ (k + 1) * q.1⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨mul_nonneg (by positivity) (le_of_lt q.2.1), hlt1⟩
  simp [dyadicSeq, hfl]

theorem dyadicSeq_ne_all_true (q : OddRat) : ∃ n : ℕ, dyadicSeq q n = false := by
  have hpos : (0 : ℚ) < 1 - q.1 := sub_pos.mpr q.2.2.1
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - q.1))
  have h2m : (m : ℚ) < (2 : ℚ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
  have hgap : (1 : ℚ) < (2 : ℚ) ^ m * (1 - q.1) := by
    have h1 := (div_lt_iff₀ hpos).mp (lt_trans hm h2m)
    linarith
  have hlt : (2 : ℚ) ^ m * q.1 < (2 : ℚ) ^ m - 1 := by linarith
  by_contra hall
  push Not at hall
  have htrue : ∀ k < m, dyadicSeq q k = true := fun k _ ↦ by
    cases hb : dyadicSeq q k
    · exact False.elim (hall k hb)
    · rfl
  have hfl : ∀ k ≤ m, ⌊(2 : ℚ) ^ k * q.1⌋ = (2 : ℤ) ^ k - 1 := by
    intro k hk
    induction k with
    | zero =>
      rw [pow_zero, one_mul, pow_zero, sub_self, Int.floor_eq_zero_iff]
      exact ⟨le_of_lt q.2.1, q.2.2.1⟩
    | succ k ih =>
      rw [floor_two_pow_succ q k, ih (Nat.le_of_succ_le hk), htrue k hk]
      simp [pow_succ]; ring
  have hflm := hfl m le_rfl
  have hle : ((2 : ℤ) ^ m - 1 : ℚ) ≤ (2 : ℚ) ^ m * q.1 := by
    have := Int.floor_le ((2 : ℚ) ^ m * q.1)
    rw [hflm] at this
    exact_mod_cast this
  push_cast at hle
  linarith

theorem dyadicSeq_ne_all_false (q : OddRat) : ∃ n : ℕ, dyadicSeq q n = true := by
  by_contra hall; push Not at hall
  have hfl : ∀ n, ⌊(2 : ℚ) ^ n * q.1⌋ = 0 := by
    intro n; induction n with
    | zero =>
      rw [pow_zero, one_mul, Int.floor_eq_zero_iff]
      exact ⟨le_of_lt q.2.1, q.2.2.1⟩
    | succ n ih =>
      have hf : dyadicSeq q n = false := by
        cases hb : dyadicSeq q n
        · rfl
        · exact False.elim (hall n hb)
      rw [floor_two_pow_succ q n, ih, hf]; simp
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / q.1)
  have h2m : (m : ℚ) < (2 : ℚ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
  have hgt1 : 1 < (2 : ℚ) ^ m * q.1 := by
    have := (div_lt_iff₀ q.2.1).mp (lt_trans hm h2m); linarith
  have hle1 : (2 : ℚ) ^ m * q.1 < 1 := by
    have := Int.lt_floor_add_one ((2 : ℚ) ^ m * q.1); rw [hfl m] at this; simpa using this
  linarith

/-! ### Dense-gap filling for any countable linear order with `⊥ < ⊤` -/

private abbrev UnitRat := { r : ℚ // (0 : ℚ) ≤ r ∧ r < 1 }

private def IsSuccPair {Q : Type*} [LinearOrder Q] (x y : Q) : Prop :=
  x < y ∧ ∀ z : Q, x < z → y ≤ z

private structure DenseFill (Q : Type*) [LinearOrder Q] where
  fst : Q
  snd : UnitRat
  valid : snd.1 = 0 ∨ ∃ y : Q, IsSuccPair fst y

private instance {Q : Type*} [LinearOrder Q] [Countable Q] : Countable (DenseFill Q) :=
  Function.Injective.countable (f := fun d : DenseFill Q ↦ (d.fst, d.snd)) fun a b h ↦ by
    cases a; cases b
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    rfl

private instance {Q : Type*} [LinearOrder Q] : LinearOrder (DenseFill Q) :=
  LinearOrder.lift' (fun d : DenseFill Q ↦ toLex (d.fst, d.snd.1))
    fun a b h ↦ by
      have h' : (a.fst, a.snd.1) = (b.fst, b.snd.1) := congrArg ofLex h
      cases a; cases b
      rcases Prod.mk.inj h' with ⟨rfl, h2⟩
      have hs : _ := Subtype.ext h2
      subst hs
      rfl

private theorem denseFill_lt_iff {Q : Type*} [LinearOrder Q] (a b : DenseFill Q) :
    a < b ↔ a.fst < b.fst ∨ (a.fst = b.fst ∧ a.snd.1 < b.snd.1) :=
  Prod.Lex.lt_iff

private def denseEmbed {Q : Type*} [LinearOrder Q] (q : Q) : DenseFill Q :=
  ⟨q, ⟨0, le_rfl, by norm_num⟩, Or.inl rfl⟩

private theorem denseEmbed_strictMono {Q : Type*} [LinearOrder Q] :
    StrictMono (denseEmbed (Q := Q)) := by
  intro a b hab
  exact (denseFill_lt_iff _ _).mpr (Or.inl hab)

private abbrev OpenDenseFill (Q : Type*) [LinearOrder Q] [OrderBot Q] [OrderTop Q] :=
  { d : DenseFill Q // denseEmbed ⊥ < d ∧ d < denseEmbed ⊤ }

private theorem denseFill_exists_between {Q : Type*} [LinearOrder Q]
    {a b : DenseFill Q} (hab : a < b) : ∃ c : DenseFill Q, a < c ∧ c < b := by
  rcases (denseFill_lt_iff a b).mp hab with hlt | ⟨heq, hrlt⟩
  · by_cases hmid : ∃ y : Q, a.fst < y ∧ y < b.fst
    · rcases hmid with ⟨y, hay, hyb⟩
      refine ⟨denseEmbed y, (denseFill_lt_iff _ _).mpr (Or.inl hay),
        (denseFill_lt_iff _ _).mpr (Or.inl hyb)⟩
    · have hsucc : IsSuccPair a.fst b.fst := by
        refine ⟨hlt, fun z haz ↦ ?_⟩
        by_contra hltz
        exact hmid ⟨z, haz, not_le.mp hltz⟩
      let r' : UnitRat := ⟨(a.snd.1 + 1) / 2, by linarith [a.snd.2.1], by linarith [a.snd.2.2]⟩
      refine ⟨⟨a.fst, r', Or.inr ⟨b.fst, hsucc⟩⟩,
        (denseFill_lt_iff _ _).mpr (Or.inr ⟨rfl, by simp only [r']; linarith [a.snd.2.2]⟩),
        (denseFill_lt_iff _ _).mpr (Or.inl hlt)⟩
  · have hsucc : ∃ y : Q, IsSuccPair a.fst y := by
      rcases b.valid with hb0 | hsb
      · linarith [a.snd.2.1]
      · rwa [← heq] at hsb
    let r' : UnitRat :=
      ⟨(a.snd.1 + b.snd.1) / 2, by linarith [a.snd.2.1, b.snd.2.1],
        by linarith [a.snd.2.2, b.snd.2.2]⟩
    refine ⟨⟨a.fst, r', Or.inr hsucc⟩,
      (denseFill_lt_iff _ _).mpr (Or.inr ⟨rfl, by simp only [r']; linarith⟩),
      (denseFill_lt_iff _ _).mpr (Or.inr ⟨heq, by simp only [r']; linarith⟩)⟩

/-- Every countable linear order `Q` with `⊥ < ⊤` embeds strictly monotonically into
`{0, 1} ∪ OddRat ⊆ [0, 1]`, mapping `⊥ ↦ 0`, `⊤ ↦ 1`, and preserving all existing nonempty infima
and suprema. -/
theorem exists_complete_embed_oddRat {Q : Type*} [LinearOrder Q] [OrderBot Q] [OrderTop Q]
    [Countable Q] (hbt : (⊥ : Q) < ⊤) :
    ∃ (e : Q → ℝ) (eOdd : ∀ q : Q, q ≠ ⊥ → q ≠ ⊤ → OddRat),
      e ⊥ = 0 ∧ e ⊤ = 1 ∧
      (∀ (q : Q) (h0 : q ≠ ⊥) (h1 : q ≠ ⊤), e q = (eOdd q h0 h1).1) ∧
      StrictMono e ∧
      (∀ (S : Set Q) (a : Q), IsGLB S a → S.Nonempty → sInf (e '' S) = e a) ∧
      (∀ (S : Set Q) (a : Q), IsLUB S a → S.Nonempty → sSup (e '' S) = e a) := by
  have hneO : Nonempty (OpenDenseFill Q) := by
    obtain ⟨c, h1, h2⟩ := denseFill_exists_between (denseEmbed_strictMono hbt)
    exact ⟨⟨c, h1, h2⟩⟩
  have hdenseO : DenselyOrdered (OpenDenseFill Q) := ⟨fun a b hab ↦ by
    obtain ⟨c, hac, hcb⟩ := denseFill_exists_between hab
    exact ⟨⟨c, lt_trans a.2.1 hac, lt_trans hcb b.2.2⟩, hac, hcb⟩⟩
  have hnoMinO : NoMinOrder (OpenDenseFill Q) := ⟨fun a ↦ by
    obtain ⟨c, h1, h2⟩ := denseFill_exists_between a.2.1
    exact ⟨⟨c, h1, lt_trans h2 a.2.2⟩, h2⟩⟩
  have hnoMaxO : NoMaxOrder (OpenDenseFill Q) := ⟨fun a ↦ by
    obtain ⟨c, h1, h2⟩ := denseFill_exists_between a.2.2
    exact ⟨⟨c, lt_trans a.2.1 h1, h2⟩, h1⟩⟩
  obtain ⟨iso⟩ := @Order.iso_of_countable_dense (OpenDenseFill Q) OddRat _ _ _
    hdenseO hnoMinO hnoMaxO hneO _ _ _ _ _
  let eFill : DenseFill Q → ℝ := fun d ↦
    if h : denseEmbed ⊥ < d ∧ d < denseEmbed ⊤ then ((iso ⟨d, h⟩).1 : ℝ)
    else if d = denseEmbed ⊥ then 0 else 1
  have heFill_bot : eFill (denseEmbed ⊥) = 0 := by simp [eFill]
  have heFill_top : eFill (denseEmbed ⊤) = 1 := by
    have hne : denseEmbed (⊤ : Q) ≠ denseEmbed ⊥ :=
      ne_of_gt (denseEmbed_strictMono hbt)
    simp [eFill, hne]
  have heFill_open : ∀ (d : DenseFill Q) (h : denseEmbed ⊥ < d ∧ d < denseEmbed ⊤),
      eFill d = ((iso ⟨d, h⟩).1 : ℝ) := by
    intro d h; simp [eFill, h]
  have heFill_mono : ∀ {a b : DenseFill Q},
      denseEmbed ⊥ ≤ a → b ≤ denseEmbed ⊤ → a < b → eFill a < eFill b := by
    intro a b ha hb hab
    by_cases ha0 : a = denseEmbed ⊥
    · subst ha0
      by_cases hb1 : b = denseEmbed ⊤
      · subst hb1; rw [heFill_bot, heFill_top]; norm_num
      · have hopen : denseEmbed ⊥ < b ∧ b < denseEmbed ⊤ :=
          ⟨hab, lt_of_le_of_ne hb hb1⟩
        rw [heFill_bot, heFill_open b hopen]
        exact_mod_cast (iso ⟨b, hopen⟩).2.1
    · have ha_gt : denseEmbed ⊥ < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have ha_lt : a < denseEmbed ⊤ := lt_of_lt_of_le hab hb
      by_cases hb1 : b = denseEmbed ⊤
      · subst hb1
        rw [heFill_open a ⟨ha_gt, ha_lt⟩, heFill_top]
        exact_mod_cast (iso ⟨a, ⟨ha_gt, ha_lt⟩⟩).2.2.1
      · have hb_open : denseEmbed ⊥ < b ∧ b < denseEmbed ⊤ :=
          ⟨lt_trans ha_gt hab, lt_of_le_of_ne hb hb1⟩
        rw [heFill_open a ⟨ha_gt, ha_lt⟩, heFill_open b hb_open]
        exact_mod_cast iso.strictMono (show (⟨a, ⟨ha_gt, ha_lt⟩⟩ : OpenDenseFill Q) <
          ⟨b, hb_open⟩ from hab)
  have heFill_ge0 : ∀ q : Q, 0 ≤ eFill (denseEmbed q) := by
    intro q
    by_cases h0 : q = ⊥
    · subst h0; rw [heFill_bot]
    · exact le_of_lt (heFill_bot ▸ heFill_mono le_rfl
        (denseEmbed_strictMono.monotone le_top)
        (denseEmbed_strictMono (bot_lt_iff_ne_bot.mpr h0)))
  have heFill_le1 : ∀ q : Q, eFill (denseEmbed q) ≤ 1 := by
    intro q
    by_cases h1 : q = ⊤
    · subst h1; rw [heFill_top]
    · exact le_of_lt (heFill_top ▸ heFill_mono (denseEmbed_strictMono.monotone bot_le) le_rfl
        (denseEmbed_strictMono (lt_top_iff_ne_top.mpr h1)))
  let e : Q → ℝ := fun q ↦ eFill (denseEmbed q)
  let eOdd : ∀ q : Q, q ≠ ⊥ → q ≠ ⊤ → OddRat := fun q h0 h1 ↦
    iso ⟨denseEmbed q, denseEmbed_strictMono (bot_lt_iff_ne_bot.mpr h0),
      denseEmbed_strictMono (lt_top_iff_ne_top.mpr h1)⟩
  have he_strict : StrictMono e := fun a b hab ↦
    heFill_mono (denseEmbed_strictMono.monotone bot_le)
      (denseEmbed_strictMono.monotone le_top) (denseEmbed_strictMono hab)
  refine ⟨e, eOdd, heFill_bot, heFill_top, fun q h0 h1 ↦ ?_, he_strict, ?_, ?_⟩
  · exact heFill_open (denseEmbed q)
      ⟨denseEmbed_strictMono (bot_lt_iff_ne_bot.mpr h0),
       denseEmbed_strictMono (lt_top_iff_ne_top.mpr h1)⟩
  · intro S a hglb hne
    have hbb : BddBelow (e '' S) := ⟨0, by rintro _ ⟨s, _, rfl⟩; exact heFill_ge0 s⟩
    have hle : e a ≤ sInf (e '' S) :=
      le_csInf (hne.image e) (by rintro _ ⟨s, hs, rfl⟩; exact he_strict.monotone (hglb.1 hs))
    refine le_antisymm ?_ hle
    by_contra hlt
    push Not at hlt
    have hlo0 : (0 : ℝ) ≤ e a := heFill_ge0 a
    have hhi1 : sInf (e '' S) ≤ 1 := by
      rcases hne with ⟨s₀, hs₀⟩
      exact le_trans (csInf_le hbb ⟨s₀, hs₀, rfl⟩) (heFill_le1 s₀)
    obtain ⟨r₁, hr1a, hr1m⟩ := exists_rat_btwn hlt
    obtain ⟨r₂, hr12, hr2m⟩ := exists_rat_btwn hr1m
    have hr1_nn : (0 : ℚ) ≤ r₁ := by exact_mod_cast le_trans hlo0 (le_of_lt hr1a)
    have hr2_le1 : r₂ ≤ 1 := by exact_mod_cast le_trans (le_of_lt hr2m) hhi1
    obtain ⟨qrat, hq1, hq2⟩ := exists_oddRat_btwn hr1_nn hr2_le1 (by exact_mod_cast hr12)
    have hq_gt : e a < (qrat.1 : ℝ) := lt_trans hr1a (by exact_mod_cast hq1)
    have hq_lt : (qrat.1 : ℝ) < sInf (e '' S) := lt_trans (by exact_mod_cast hq2) hr2m
    set d : OpenDenseFill Q := iso.symm qrat
    have hd_eq : eFill d.1 = (qrat.1 : ℝ) := by
      rw [heFill_open d.1 d.2]
      simp [d]
    have ha_lt_d : denseEmbed a < d.1 := by
      by_contra hge
      have h1 : eFill d.1 ≤ e a := by
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt'
        · exact le_of_eq (congrArg eFill heq)
        · exact le_of_lt (heFill_mono (le_of_lt d.2.1)
            (denseEmbed_strictMono.monotone le_top) hlt')
      linarith
    have hd_lt_s : ∀ s ∈ S, d.1 < denseEmbed s := by
      intro s hs
      by_contra hge
      have h1 : e s ≤ eFill d.1 := by
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt'
        · exact le_of_eq (congrArg eFill heq)
        · exact le_of_lt (heFill_mono (denseEmbed_strictMono.monotone bot_le)
            (le_of_lt d.2.2) hlt')
      have h2 : sInf (e '' S) ≤ e s := csInf_le hbb ⟨s, hs, rfl⟩
      linarith
    rcases (denseFill_lt_iff (denseEmbed a) d.1).mp ha_lt_d with hlt_x | ⟨heq_x, hpos_r⟩
    · have hlb : d.1.fst ∈ lowerBounds S := by
        intro s hs
        rcases (denseFill_lt_iff d.1 (denseEmbed s)).mp (hd_lt_s s hs) with h1 | ⟨h1, _⟩
        · exact le_of_lt h1
        · exact le_of_eq h1
      exact not_lt_of_ge (hglb.2 hlb) hlt_x
    · have hsucc : ∃ y : Q, IsSuccPair a y := by
        rcases d.1.valid with hr0 | hsp
        · change (0 : ℚ) < d.1.snd.1 at hpos_r
          linarith
        · rwa [← heq_x] at hsp
      rcases hsucc with ⟨y, hay, hy_min⟩
      have ha_not_mem : a ∉ S := fun haS ↦
        not_lt_of_ge (csInf_le hbb ⟨a, haS, rfl⟩) hlt
      have hlb : y ∈ lowerBounds S := by
        intro s hs
        have has : a ≤ s := hglb.1 hs
        have hne_as : a ≠ s := fun h ↦ ha_not_mem (h ▸ hs)
        exact hy_min s (lt_of_le_of_ne has hne_as)
      exact not_lt_of_ge (hglb.2 hlb) hay
  · intro S a hlub hne
    have hba : BddAbove (e '' S) := ⟨1, by rintro _ ⟨s, _, rfl⟩; exact heFill_le1 s⟩
    have hle : sSup (e '' S) ≤ e a :=
      csSup_le (hne.image e) (by rintro _ ⟨s, hs, rfl⟩; exact he_strict.monotone (hlub.1 hs))
    refine le_antisymm hle ?_
    by_contra hlt
    push Not at hlt
    have hlo0 : (0 : ℝ) ≤ sSup (e '' S) := by
      rcases hne with ⟨s₀, hs₀⟩
      exact le_trans (heFill_ge0 s₀) (le_csSup hba ⟨s₀, hs₀, rfl⟩)
    have hhi1 : e a ≤ 1 := heFill_le1 a
    obtain ⟨r₁, hr1m, hr1a⟩ := exists_rat_btwn hlt
    obtain ⟨r₂, hr12, hr2a⟩ := exists_rat_btwn hr1a
    have hr1_nn : (0 : ℚ) ≤ r₁ := by exact_mod_cast le_trans hlo0 (le_of_lt hr1m)
    have hr2_le1 : r₂ ≤ 1 := by exact_mod_cast le_trans (le_of_lt hr2a) hhi1
    obtain ⟨qrat, hq1, hq2⟩ := exists_oddRat_btwn hr1_nn hr2_le1 (by exact_mod_cast hr12)
    have hq_gt : sSup (e '' S) < (qrat.1 : ℝ) := lt_trans hr1m (by exact_mod_cast hq1)
    have hq_lt : (qrat.1 : ℝ) < e a := lt_trans (by exact_mod_cast hq2) hr2a
    set d : OpenDenseFill Q := iso.symm qrat
    have hd_eq : eFill d.1 = (qrat.1 : ℝ) := by
      rw [heFill_open d.1 d.2]
      simp [d]
    have hd_lt_a : d.1 < denseEmbed a := by
      by_contra hge
      have h1 : e a ≤ eFill d.1 := by
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt'
        · exact le_of_eq (congrArg eFill heq)
        · exact le_of_lt (heFill_mono (denseEmbed_strictMono.monotone bot_le)
            (le_of_lt d.2.2) hlt')
      linarith
    have hs_lt_d : ∀ s ∈ S, denseEmbed s < d.1 := by
      intro s hs
      by_contra hge
      have h1 : eFill d.1 ≤ e s := by
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt'
        · exact le_of_eq (congrArg eFill heq)
        · exact le_of_lt (heFill_mono (le_of_lt d.2.1)
            (denseEmbed_strictMono.monotone le_top) hlt')
      have h2 : e s ≤ sSup (e '' S) := le_csSup hba ⟨s, hs, rfl⟩
      linarith
    have hx_lt_a : d.1.fst < a := by
      rcases (denseFill_lt_iff d.1 (denseEmbed a)).mp hd_lt_a with h1 | ⟨_, h2⟩
      · exact h1
      · change d.1.snd.1 < (0 : ℚ) at h2
        linarith [d.1.snd.2.1]
    have hub : d.1.fst ∈ upperBounds S := by
      intro s hs
      rcases (denseFill_lt_iff (denseEmbed s) d.1).mp (hs_lt_d s hs) with h1 | ⟨h1, _⟩
      · exact le_of_lt h1
      · exact le_of_eq h1
    exact not_lt_of_ge (hlub.2 hub) hx_lt_a

/-- Every countable linear order `Q` with `⊥ < ⊤` admits a strictly monotone embedding into
`VStd = [0, 1]` mapping `⊥ ↦ 0`, `⊤ ↦ 1`, and preserving all existing nonempty infima and
suprema. -/
theorem exists_complete_embed_VStd {Q : Type*} [LinearOrder Q] [OrderBot Q] [OrderTop Q]
    [Countable Q] (hbt : (⊥ : Q) < ⊤) :
    ∃ e : Q → ℝ,
      e ⊥ = 0 ∧ e ⊤ = 1 ∧ StrictMono e ∧ (∀ q, e q ∈ VStd) ∧
      (∀ (S : Set Q) (a : Q), IsGLB S a → S.Nonempty → sInf (e '' S) = e a) ∧
      (∀ (S : Set Q) (a : Q), IsLUB S a → S.Nonempty → sSup (e '' S) = e a) := by
  obtain ⟨e, _, hbot, htop, _, hmono, hglb, hlub⟩ := exists_complete_embed_oddRat hbt
  refine ⟨e, hbot, htop, hmono, fun q ↦ ?_, hglb, hlub⟩
  rw [mem_VStd_iff]
  exact ⟨hbot ▸ hmono.monotone bot_le, htop ▸ hmono.monotone le_top⟩

end OddRatAndDenseFill

end Papers.arxiv_2512_05772

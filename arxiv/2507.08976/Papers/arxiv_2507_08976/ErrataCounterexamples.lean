module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Matthew Evans, "Nilpotent BCK-algebras",
   arXiv:2507.08976, https://arxiv.org/abs/2507.08976v3. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
public import Papers.arxiv_2507_08976.Examples
import Papers.arxiv_2507_08976.NilpotenceProperties
public import Papers.arxiv_2507_08976.Preliminaries
public import Papers.arxiv_2507_08976.VarietyAndFiniteNilpotence

/-!
# Verified Counterexamples and Sharp-Boundary Remarks (`v3`)

This module formalizes concrete subtractive BCK-algebra counterexamples (under standard Lean axioms
`propext`, `Classical.choice`, `Quot.sound`) supporting the `## Formalization Notes` and
`## Refuted Key Results` sections of `Papers/arxiv_2507_08976/README.md` for `arXiv:2507.08976`
(`v3`, `Nilpotent_BCK-algebras__draft_2_.tex`):

1. **Sharp-boundary remarks for Sections 2–3**:
   - `wronskiSortClassCongr` and `wronski_bckCongr_lt_idealCongr_zeroClass`: in Wroński's algebra
     $\mathbf{U}$ (`WronskiElem`), the 3-class congruence $\theta$ is strictly smaller than
     $\theta_{[0]_\theta}$ (`Nilpotent_BCK-algebras__draft_2_.tex:228`, `\cite{wronski83}`),
     witnessed by $(a_0, b_0) \in \theta_{[0]_\theta} \setminus \theta$.
   - `wronski_pseudoComm_symm_not_bckMeet_comm`: in Wroński's algebra $\mathbf{U}$ (`WronskiElem`),
     $[a_0, b_0] = 1 = [b_0, a_0]$ yet `bckMeet (a 0) (b 0) ≠ bckMeet (b 0) (a 0)`, illustrating
     why Lemma `\ref{simple properties}` (`Nilpotent_BCK-algebras__draft_2_.tex:280-289`) does not
     upgrade $[x, y] = [y, x]$ to $x \wedge y = y \wedge x$ (only $[x, y] = 0 \land [y, x] = 0$
     yields `bckMeet_comm_of_pseudoComm_eq_zero`).
   - `commSubalgebra_prod_ne_example`: on $\mathbf{M}_2 \times \mathbf{M}_2$ with nonempty sets
     $S = T = \{1\}$ and $U = V = \{2\}$, $[S \times T, U \times V] \ne [S, U] \times [T, V]$,
     showing why Lemma `\ref{derived products and inclusions}`(2)
     (`Nilpotent_BCK-algebras__draft_2_.tex:322-323`) holds as an inclusion `≤` rather than
     equality when $0$ is absent from $S \cup U$ and $T \cup V$.
2. **Upper central series refutation (Section 4)**:
   - `UpperSeriesCounterexample` ($\mathbf{E}_4 = \{0, 1, 2, 3\}$),
     `upperSeriesCounterexample_disproves_upperCentral_ascending`, and
     `upperSeriesCounterexample_disproves_centralSeries_and_corollaries`: $Z_1(\mathbf{E}_4) =
     \mathbf{E}_4$ whereas $(\mathbf{E}_4)_{(k)} = \{0, 1\} \ne \{0\}$ for all $k \ge 1$, refuting
     the Lemma at `Nilpotent_BCK-algebras__draft_2_.tex:490-492`, Theorem `\ref{central series
     props}`(3) (`Nilpotent_BCK-algebras__draft_2_.tex:547`), and the backward directions of the
     Corollaries at `Nilpotent_BCK-algebras__draft_2_.tex:566-572`.
3. **Dudek's Lemma 1, $\mathbf{M}_n$, and finite-height nilpotence refutations (Sections 4–5)**:
   - `chainBCK2_disproves_dudek_lem1` and `alg1_disproves_dudek_lem1`: under `v3`'s
     $x \wedge y := x \cdot (x \cdot y)$, $[1, 2] = 1$ in $\mathbf{M}_2$ and $[1, 3] = 1$ in
     $\mathbf{A}$, refuting Lemma `\ref{lem1}` (`Nilpotent_BCK-algebras__draft_2_.tex:810-812`).
   - `chainBCK3_disproves_example_Mn`: $(\mathbf{M}_3)_{(2)} = (\mathbf{M}_3)_{(3)} = \{0, 1, 2\}$
     and $\mathbf{M}_3$ is not nilpotent, refuting Example `\ref{Mn's}`
     (`Nilpotent_BCK-algebras__draft_2_.tex:605-618`).
   - `chainBCK2_disproves_finite_isNilpotent` and `alg1_disproves_finite_isNilpotent`:
     $\mathbf{M}_2$ (order $3$, height $\le 3$) and $\mathbf{A}$ (order $5$) are finite solvable
     non-nilpotent algebras, refuting Theorem `\ref{fin = nil}`
     (`Nilpotent_BCK-algebras__draft_2_.tex:827-829`) and its Corollary (lines 839–841).
4. **Quasivariety Lemma literal $c$-argument refutation (Section 5)**:
   - `alg3_disproves_lemma53_literal` and `wronski_disproves_lemma53_literal`: $\mathbf{B} \in
     \mathtt{BCK}_2$ and $\mathbf{U} \in \mathtt{BCK}_2$ have non-zero binary pseudocommutators
     $[2, 3] = 1$ and $[a_0, b_0] = 1$, refuting the literal $c$-argument statement at
     `Nilpotent_BCK-algebras__draft_2_.tex:727-729`.
5. **Standing-hypothesis non-vacuity witnesses**:
   - `nonVacuity_finite_isNilpotent` and `nonVacuity_upperSeries_alg3` on `Alg3`.
-/

namespace Papers.arxiv_2507_08976

open SubtractiveBCKAlgebra

public section

section Counterexamples

/-- Section 2 remark (`Nilpotent_BCK-algebras__draft_2_.tex:228`, `\cite{wronski83}`):
Wroński's 3-class partition on $\mathbf{U}$ (`WronskiElem`) as a BCK-congruence `BCKCongr`. -/
def wronskiSortClassCongr : BCKCongr WronskiElem where
  r x y := WronskiElem.sortClass x = WronskiElem.sortClass y
  iseqv :=
    { refl _ := rfl
      symm h := h.symm
      trans h₁ h₂ := h₁.trans h₂ }
  bckSub_congr hx hy := by
    rw [WronskiElem.sortClass_sub, WronskiElem.sortClass_sub, hx, hy]

@[simp]
theorem wronskiSortClassCongr_r (x y : WronskiElem) :
    wronskiSortClassCongr.r x y ↔ WronskiElem.sortClass x = WronskiElem.sortClass y :=
  Iff.rfl

/-- Section 2 remark (`Nilpotent_BCK-algebras__draft_2_.tex:228`, `\cite{wronski83}`): in a
BCK-algebra $\mathbf{A}$, a congruence $\theta$ is generally smaller than $\theta_{[0]_\theta}$.
On Wroński's algebra $\mathbf{U}$ (`WronskiElem`), `wronskiSortClassCongr` is contained in
`idealCongr wronskiSortClassCongr.zeroClassIdeal`, while $(a_0, b_0)$ belongs to
$\theta_{[0]_\theta}$ (since $a_0 \cdot b_0 = 1 = b_0 \cdot a_0$ lies in $[0]_\theta$) yet not
to $\theta$ (since $\mathrm{sortClass}(a_0) = 1 \ne 2 = \mathrm{sortClass}(b_0)$). -/
theorem wronski_bckCongr_lt_idealCongr_zeroClass :
    (∀ x y : WronskiElem, wronskiSortClassCongr.r x y →
      (idealCongr wronskiSortClassCongr.zeroClassIdeal).r x y) ∧
    (idealCongr wronskiSortClassCongr.zeroClassIdeal).r
      (WronskiElem.a 0) (WronskiElem.b 0) ∧
    ¬ wronskiSortClassCongr.r (WronskiElem.a 0) (WronskiElem.b 0) := by
  refine ⟨fun _ _ h ↦ bckCongr_le_idealCongr_zeroClass wronskiSortClassCongr h, ?_, ?_⟩
  · simp only [idealCongr_r, BCKCongr.mem_zeroClassIdeal, wronskiSortClassCongr_r,
      WronskiElem.bckSub_eq_sub, WronskiElem.sub_def, WronskiElem.zero_eq_num_zero,
      WronskiElem.sortClass_num, and_self]
  · simp only [wronskiSortClassCongr_r, WronskiElem.sortClass_a, WronskiElem.sortClass_b]
    decide

/-- Sharp-boundary remark (`Nilpotent_BCK-algebras__draft_2_.tex:280-289`, Lemma
`\ref{simple properties}`): illustrates why Lemma `\ref{simple properties}` does not upgrade
$[x, y] = [y, x]$ to $x \wedge y = y \wedge x$ (only $[x, y] = 0 \land [y, x] = 0$ yields
`bckMeet_comm_of_pseudoComm_eq_zero`). In Wroński's algebra $\mathbf{U}$ (`WronskiElem`),
$[a_0, b_0] = 1 = [b_0, a_0]$, whereas
`bckMeet (a 0) (b 0) = b 1 ≠ a 1 = bckMeet (b 0) (a 0)`. -/
theorem wronski_pseudoComm_symm_not_bckMeet_comm :
    pseudoComm (WronskiElem.a 0) (WronskiElem.b 0) =
      pseudoComm (WronskiElem.b 0) (WronskiElem.a 0) ∧
    bckMeet (WronskiElem.a 0) (WronskiElem.b 0) ≠
      bckMeet (WronskiElem.b 0) (WronskiElem.a 0) := by
  refine ⟨?_, ?_⟩
  · rw [WronskiElem.pseudoComm_a_zero_b_zero, WronskiElem.pseudoComm_b_a]
    simp
  · intro h
    simp only [bckMeet_def, WronskiElem.bckSub_eq_sub, WronskiElem.sub_def] at h
    nomatch h

/-- Sharp-boundary remark for Lemma `\ref{derived products and inclusions}`(2)
(`Nilpotent_BCK-algebras__draft_2_.tex:322-323`): shows why the product identity holds as an
inclusion $[S \times T, U \times V]_{\mathbf{A} \times \mathbf{B}} \le
[S, U]_{\mathbf{A}} \times [T, V]_{\mathbf{B}}$ (`commSubalgebra_prod_le`) rather than equality
when $0$ is absent from $S \cup U$ and $T \cup V$. On $\mathbf{M}_2 \times \mathbf{M}_2$ with
nonempty sets $S = T = \{1\}$ and $U = V = \{2\}$, $[S \times T, U \times V] =
\{(0, 0), (1, 1)\} \ne \{0, 1\} \times \{0, 1\} = [S, U] \times [T, V]$, showing that the
zero-membership hypotheses in `commSubalgebra_prod_eq` are sharp. -/
theorem commSubalgebra_prod_ne_example :
    let S : Set (ChainBCK 2) := {1}
    let U : Set (ChainBCK 2) := {2}
    S.Nonempty ∧ U.Nonempty ∧
      commSubalgebra (S ×ˢ S) (U ×ˢ U) ≠
        prodSubalgebra (commSubalgebra S U) (commSubalgebra S U) := by
  refine ⟨⟨1, rfl⟩, ⟨2, rfl⟩, fun heq ↦ ?_⟩
  have hmem : ((1 : ChainBCK 2), (0 : ChainBCK 2)) ∈
      prodSubalgebra (commSubalgebra ({1} : Set (ChainBCK 2)) ({2} : Set (ChainBCK 2)))
        (commSubalgebra ({1} : Set (ChainBCK 2)) ({2} : Set (ChainBCK 2))) := by
    refine ⟨?_, (commSubalgebra _ _).zero_mem⟩
    rw [commSubalgebra_def]
    exact BCKSubalgebra.subset_closure ⟨1, rfl, 2, rfl, by decide⟩
  rw [← heq] at hmem
  have hdiag : ∀ p ∈ commSubalgebra (({1} : Set (ChainBCK 2)) ×ˢ ({1} : Set (ChainBCK 2)))
      (({2} : Set (ChainBCK 2)) ×ˢ ({2} : Set (ChainBCK 2))),
      p = ((0 : ChainBCK 2), (0 : ChainBCK 2)) ∨ p = ((1 : ChainBCK 2), (1 : ChainBCK 2)) := by
    intro p hp
    rw [commSubalgebra_def, BCKSubalgebra.mem_closure_iff] at hp
    induction hp with
    | basic h =>
      rcases h with ⟨a, ha, b, hb, rfl⟩
      rw [Set.mem_prod, Set.mem_singleton_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with ⟨ha1, ha2⟩
      rcases hb with ⟨hb1, hb2⟩
      have ha' : a = (1, 1) := Prod.ext ha1 ha2
      have hb' : b = (2, 2) := Prod.ext hb1 hb2
      subst ha' hb'
      right; decide
    | zero => exact Or.inl rfl
    | bckSub _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | rfl <;> rcases ih₂ with rfl | rfl <;> decide
  rcases hdiag ((1 : ChainBCK 2), (0 : ChainBCK 2)) hmem with h0 | h1
  · nomatch congrArg Prod.fst h0
  · nomatch congrArg Prod.snd h1

/-- 4-element subtractive BCK-algebra $\mathbf{E}_4 = \{0, 1, 2, 3\}$ serving as a `v3`
counterexample to the upper central series lemma (`Nilpotent_BCK-algebras__draft_2_.tex:490-492`),
Theorem `\ref{central series props}`(3) (line 547), and the Corollaries at lines 566–572. -/
@[expose] def UpperSeriesCounterexample : Type := Fin 4
instance instDecidableEqUpperSeriesCounterexample : DecidableEq UpperSeriesCounterexample :=
  inferInstanceAs (DecidableEq (Fin 4))
instance instFintypeUpperSeriesCounterexample : Fintype UpperSeriesCounterexample :=
  inferInstanceAs (Fintype (Fin 4))
instance instOfNatUpperSeriesCounterexample (m : ℕ) : OfNat UpperSeriesCounterexample m :=
  inferInstanceAs (OfNat (Fin 4) m)

/-- Subtraction table on $\mathbf{E}_4 = \{0, 1, 2, 3\}$ where $S_1(\mathbf{E}_4) = \{0, 2, 3\}$
generates $1 = 3 \cdot 2$ with $[1, 2] = 1 \ne 0$. -/
@[expose] def upperCounterSub : UpperSeriesCounterexample → UpperSeriesCounterexample →
    UpperSeriesCounterexample
  | 0, _ => 0
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 0 | 1, 3 => 0
  | 2, 0 => 2 | 2, 1 => 2 | 2, 2 => 0 | 2, 3 => 0
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0

instance instSubtractiveBCKAlgebraUpperSeriesCounterexample :
    SubtractiveBCKAlgebra UpperSeriesCounterexample where
  zero := 0
  le x y := upperCounterSub x y = 0
  bckSub := upperCounterSub
  bckSub_trans x y z := by revert x y z; decide
  bckSub_bckSub_self x y := by revert x y; decide
  bckSub_self x := by revert x; decide
  zero_bckSub x := by revert x; decide
  bckSub_antisymm {x y} := by revert x y; decide
  le_iff_bckSub_eq_zero _ _ := Iff.rfl

private theorem upperCounter_mem_upperCentralSeries_one {x : UpperSeriesCounterexample}
    (hx : ∀ y : UpperSeriesCounterexample, pseudoComm x y = 0) :
    x ∈ upperCentralSeries UpperSeriesCounterexample 1 := by
  rw [upperCentralSeries_succ]
  apply BCKSubalgebra.subset_closure
  rw [mem_upperCentralGenSet]
  intro ys hys
  cases ys with
  | nil => simp at hys
  | cons y tl =>
    cases tl with
    | cons _ _ => simp at hys
    | nil =>
      simp only [iteratedPseudoComm_cons, iteratedPseudoComm_nil]
      exact hx y

/-- In $\mathbf{E}_4$, $\{0, 2, 3\} \subseteq S_1(\mathbf{E}_4)$ and $3 \cdot 2 = 1$, so
$Z_1(\mathbf{E}_4) = \mathbf{E}_4$. -/
theorem upperSeriesCounterexample_upperCentralSeries_one :
    upperCentralSeries UpperSeriesCounterexample 1 = ⊤ := by
  apply _root_.le_antisymm le_top
  have h2 : (2 : UpperSeriesCounterexample) ∈ upperCentralSeries UpperSeriesCounterexample 1 :=
    upperCounter_mem_upperCentralSeries_one (by decide)
  have h3 : (3 : UpperSeriesCounterexample) ∈ upperCentralSeries UpperSeriesCounterexample 1 :=
    upperCounter_mem_upperCentralSeries_one (by decide)
  have h1 : (1 : UpperSeriesCounterexample) ∈ upperCentralSeries UpperSeriesCounterexample 1 :=
    (upperCentralSeries UpperSeriesCounterexample 1).bckSub_mem h3 h2
  intro x _
  fin_cases x
  · exact (upperCentralSeries UpperSeriesCounterexample 1).zero_mem
  · exact h1
  · exact h2
  · exact h3

private lemma upperCounter_pseudoComm_mem {x y : UpperSeriesCounterexample} :
    pseudoComm x y = 0 ∨ pseudoComm x y = 1 := by
  revert x y; decide

private lemma upperCounter_bckSub_mem {x y : UpperSeriesCounterexample}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    bckSub x y = 0 ∨ bckSub x y = 1 := by
  revert x y hx hy; decide

/-- For every $k \ge 1$, the lower central series of $\mathbf{E}_4$ stabilizes at
$(\mathbf{E}_4)_{(k)} = \{0, 1\}$. -/
theorem upperSeriesCounterexample_lowerCentralSeries_eq {k : ℕ} (hk : 1 ≤ k)
    (x : UpperSeriesCounterexample) :
    x ∈ lowerCentralSeries UpperSeriesCounterexample k ↔ x = 0 ∨ x = 1 := by
  induction k, hk using Nat.le_induction generalizing x with
  | base =>
    rw [lowerCentralSeries_one, derivedSubalgebra_def]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · rw [commSubalgebra_def, BCKSubalgebra.mem_closure_iff] at hx
      induction hx with
      | basic h =>
        rcases h with ⟨a, _, b, _, rfl⟩
        exact upperCounter_pseudoComm_mem
      | zero => exact Or.inl rfl
      | bckSub _ _ iha ihb => exact upperCounter_bckSub_mem iha ihb
    · rintro (rfl | rfl)
      · exact (commSubalgebra _ _).zero_mem
      · rw [commSubalgebra_def]
        exact BCKSubalgebra.subset_closure
          ⟨(1 : UpperSeriesCounterexample), Set.mem_univ _,
            (2 : UpperSeriesCounterexample), Set.mem_univ _, by decide⟩
  | succ m hm ih =>
    refine ⟨fun hx ↦ (ih x).1 (lowerCentralSeries_succ_le _ m hx), ?_⟩
    rintro (rfl | rfl)
    · exact (lowerCentralSeries UpperSeriesCounterexample (m + 1)).zero_mem
    · rw [lowerCentralSeries_succ, commSubalgebra_def]
      exact BCKSubalgebra.subset_closure
        ⟨(1 : UpperSeriesCounterexample), (ih 1).2 (Or.inr rfl),
          (2 : UpperSeriesCounterexample), Set.mem_univ _, by decide⟩

/-- $\mathbf{E}_4$ (`UpperSeriesCounterexample`) is not nilpotent because $1 \in
(\mathbf{E}_4)_{(k)}$ for all $k \in \mathbb{N}$. -/
theorem upperSeriesCounterexample_not_isNilpotent : ¬ IsNilpotent UpperSeriesCounterexample := by
  intro hnil
  rcases (isNilpotent_iff_lowerCentralSeries UpperSeriesCounterexample).1 hnil with ⟨k, hk⟩
  have hmem : (1 : UpperSeriesCounterexample) ∈ lowerCentralSeries UpperSeriesCounterexample k := by
    cases k with
    | zero => rw [lowerCentralSeries_zero]; exact BCKSubalgebra.mem_top _
    | succ m =>
      exact (upperSeriesCounterexample_lowerCentralSeries_eq (Nat.succ_pos m) 1).2 (Or.inr rfl)
  rw [hk, BCKSubalgebra.mem_bot] at hmem
  exact absurd hmem (by decide)

/-- Counterexample to the Section 4 Lemma (`Nilpotent_BCK-algebras__draft_2_.tex:490-492`):
$(Z_n(\mathbf{E}_4))_n$ is not an ascending central series because
$[Z_1(\mathbf{E}_4), \mathbf{E}_4] \not\le Z_0(\mathbf{E}_4)$. -/
theorem upperSeriesCounterexample_disproves_upperCentral_ascending :
    ¬ IsAscendingCentralSeries UpperSeriesCounterexample
      (upperCentralSeries UpperSeriesCounterexample) := by
  intro hasc
  have hcentral := hasc.central 0
  have hmem : pseudoComm (1 : UpperSeriesCounterexample) 2 ∈
      upperCentralSeries UpperSeriesCounterexample 0 := by
    apply hcentral
    rw [upperSeriesCounterexample_upperCentralSeries_one, commSubalgebra_def]
    exact BCKSubalgebra.subset_closure
      ⟨(1 : UpperSeriesCounterexample), BCKSubalgebra.mem_top _,
        (2 : UpperSeriesCounterexample), Set.mem_univ _, rfl⟩
  rw [upperCentralSeries_zero, BCKSubalgebra.mem_bot] at hmem
  have hne : pseudoComm (1 : UpperSeriesCounterexample) 2 ≠ 0 := by decide
  exact hne hmem

/-- Counterexample to Theorem `\ref{central series props}`(3)
(`Nilpotent_BCK-algebras__draft_2_.tex:547`) and the two Corollaries at lines 566–572:
$Z_1(\mathbf{E}_4) = \mathbf{E}_4$, yet $\mathbf{E}_4$ is not nilpotent,
$(\mathbf{E}_4)_{(1)} \ne \{0\}$, and $\mathbf{E}_4$ is not commutative. -/
theorem upperSeriesCounterexample_disproves_centralSeries_and_corollaries :
    upperCentralSeries UpperSeriesCounterexample 1 = ⊤ ∧
    ¬ IsNilpotent UpperSeriesCounterexample ∧
    lowerCentralSeries UpperSeriesCounterexample 1 ≠ ⊥ ∧
    ¬ IsCommutative UpperSeriesCounterexample := by
  refine ⟨upperSeriesCounterexample_upperCentralSeries_one,
    upperSeriesCounterexample_not_isNilpotent, fun hbot ↦ ?_, fun hcomm ↦ ?_⟩
  · have hmem : (1 : UpperSeriesCounterexample) ∈
        lowerCentralSeries UpperSeriesCounterexample 1 :=
      (upperSeriesCounterexample_lowerCentralSeries_eq le_rfl 1).2 (Or.inr rfl)
    rw [hbot, BCKSubalgebra.mem_bot] at hmem
    exact absurd hmem (by decide)
  · exact upperSeriesCounterexample_not_isNilpotent
      ((isCommutative_iff_nilpotenceClass_le_one UpperSeriesCounterexample).1 hcomm).1

/-- Refutation of Lemma `\ref{lem1}` (`Nilpotent_BCK-algebras__draft_2_.tex:810-812`) on
$\mathbf{M}_2$ (`ChainBCK 2`): $1 \ne 0$, yet $[1, 2] = 1$, so $\neg ([1, 2] < 1)$ in both
`instLinearOrderChainBCK 2` and the BCK order `SubtractiveBCKAlgebra.toPartialOrder`. -/
theorem chainBCK2_disproves_dudek_lem1 :
    (1 : ChainBCK 2) ≠ 0 ∧
    pseudoComm (1 : ChainBCK 2) 2 = 1 ∧
    ¬ ((pseudoComm (1 : ChainBCK 2) 2 : ChainBCK 2) < 1) ∧
    ¬ @LT.lt (ChainBCK 2) (SubtractiveBCKAlgebra.toPartialOrder (ChainBCK 2)).toLT
      (pseudoComm (1 : ChainBCK 2) 2) 1 := by
  have h12 : pseudoComm (1 : ChainBCK 2) 2 = 1 := by decide
  refine ⟨by decide, h12, ?_, ?_⟩
  · rw [h12]
    exact lt_irrefl _
  · rw [h12]
    exact @lt_irrefl _ (SubtractiveBCKAlgebra.toPartialOrder (ChainBCK 2)).toPreorder 1

/-- Refutation of Lemma `\ref{lem1}` (`Nilpotent_BCK-algebras__draft_2_.tex:810-812`) on
$\mathbf{A}$ (`Alg1` from Example `\ref{derived sub not ideal}`): $1 \ne 0$, yet $[1, 3] = 1$,
so $\neg ([1, 3] < 1)$. -/
theorem alg1_disproves_dudek_lem1 :
    (1 : Alg1) ≠ 0 ∧
    pseudoComm (1 : Alg1) 3 = 1 ∧
    ¬ ((pseudoComm (1 : Alg1) 3 : Alg1) < 1) := by
  have h13 : pseudoComm (1 : Alg1) 3 = 1 := by decide
  exact ⟨by decide, h13, by rw [h13]; exact lt_irrefl _⟩

/-- Refutation of the class-$3$ computation in Example `\ref{Mn's}`
(`Nilpotent_BCK-algebras__draft_2_.tex:605-618`) and Remark (line 620): under the `v3` operation
$x \wedge y = x \cdot (x \cdot y)$, $1, 2 \in (\mathbf{M}_3)_{(2)}$, $1 \in (\mathbf{M}_3)_{(3)}$,
$(\mathbf{M}_3)_{(3)} \ne \{0\}$, and $\mathbf{M}_3$ is not nilpotent. -/
theorem chainBCK3_disproves_example_Mn :
    (1 : ChainBCK 3) ∈ lowerCentralSeries (ChainBCK 3) 2 ∧
    (2 : ChainBCK 3) ∈ lowerCentralSeries (ChainBCK 3) 2 ∧
    (1 : ChainBCK 3) ∈ lowerCentralSeries (ChainBCK 3) 3 ∧
    lowerCentralSeries (ChainBCK 3) 3 ≠ ⊥ ∧
    ¬ IsNilpotent (ChainBCK 3) := by
  refine ⟨(mem_lowerCentralSeries_chainBCK (by omega) 1).2 (by decide),
    (mem_lowerCentralSeries_chainBCK (by omega) 2).2 (by decide),
    (mem_lowerCentralSeries_chainBCK (by omega) 1).2 (by decide),
    fun hbot ↦ ?_, chainBCK_not_isNilpotent (by omega)⟩
  have hmem : (1 : ChainBCK 3) ∈ lowerCentralSeries (ChainBCK 3) 3 :=
    (mem_lowerCentralSeries_chainBCK (by omega) 1).2 (by decide)
  rw [hbot, BCKSubalgebra.mem_bot] at hmem
  exact absurd hmem (by decide)

/-- Refutation of Theorem `\ref{fin = nil}` (`Nilpotent_BCK-algebras__draft_2_.tex:827-829`) and
its Corollary (lines 839–841): $\mathbf{M}_2$ (`ChainBCK 2`) is finite (every subset, and hence
every chain, has cardinality at most $3$) and solvable, yet not nilpotent. -/
theorem chainBCK2_disproves_finite_isNilpotent :
    Finite (ChainBCK 2) ∧
    (∀ s : Set (ChainBCK 2), s.ncard ≤ 3) ∧
    IsSolvable (ChainBCK 2) ∧
    ¬ IsNilpotent (ChainBCK 2) := by
  refine ⟨inferInstance, fun s ↦ ?_, chainBCK2_isSolvable, chainBCK_not_isNilpotent le_rfl⟩
  have hcard : Nat.card (ChainBCK 2) = 3 := by
    rw [Nat.card_eq_fintype_card]
    rfl
  exact (Set.ncard_le_card s).trans hcard.le

/-- Refutation of Theorem `\ref{fin = nil}` and its Corollary
(`Nilpotent_BCK-algebras__draft_2_.tex:827-841`) on the 5-element algebra $\mathbf{A}$ (`Alg1`):
$\mathbf{A}$ is finite and solvable, yet not nilpotent. -/
theorem alg1_disproves_finite_isNilpotent :
    Finite Alg1 ∧ IsSolvable Alg1 ∧ ¬ IsNilpotent Alg1 :=
  ⟨inferInstance, alg1_isSolvable, alg1_not_isNilpotent⟩

/-- Refutation of the literal $c$-argument statement of the Section 5 Lemma
(`Nilpotent_BCK-algebras__draft_2_.tex:727-729`) on $\mathbf{B}$ (`Alg3`): $\mathbf{B}$ is
nilpotent of class $2$, yet $[2, 3] = 1 \ne 0$. -/
theorem alg3_disproves_lemma53_literal :
    IsNilpotent Alg3 ∧ nilpotenceClass Alg3 ≤ 2 ∧ pseudoComm (2 : Alg3) 3 ≠ 0 :=
  ⟨alg3_isNilpotent, alg3_nilpotenceClass.1.le, by decide⟩

/-- Refutation of the literal $c$-argument statement of the Section 5 Lemma
(`Nilpotent_BCK-algebras__draft_2_.tex:727-729`) on Wroński's algebra $\mathbf{U}$
(`WronskiElem`): $\mathbf{U}$ is nilpotent of class $2$, yet $[a_0, b_0] = 1 \ne 0$. -/
theorem wronski_disproves_lemma53_literal :
    IsNilpotent WronskiElem ∧
    nilpotenceClass WronskiElem ≤ 2 ∧
    pseudoComm (WronskiElem.a 0) (WronskiElem.b 0) ≠ 0 := by
  refine ⟨WronskiElem.isNilpotent, WronskiElem.nilpotenceClass_eq_two.le, ?_⟩
  rw [WronskiElem.pseudoComm_a_zero_b_zero, WronskiElem.zero_eq_num_zero]
  intro h
  nomatch h

/-- Unconditional standing-hypothesis non-vacuity witness for finite non-commutative nilpotence
and `BCKSubalgebra.isNilpotent` on the 8-element algebra $\mathbf{B}$ (`Alg3`) and
$\mathbf{B}_{(1)}$. -/
theorem nonVacuity_finite_isNilpotent :
    Finite Alg3 ∧
    IsNilpotent Alg3 ∧
    ¬ IsCommutative Alg3 ∧
    IsNilpotent (lowerCentralSeries Alg3 1) ∧
    nilpotenceClass (lowerCentralSeries Alg3 1) ≤ nilpotenceClass Alg3 :=
  ⟨inferInstance, alg3_isNilpotent, alg3_nilpotenceClass.2,
    BCKSubalgebra.isNilpotent (lowerCentralSeries Alg3 1) alg3_isNilpotent,
    BCKSubalgebra.nilpotenceClass_le (lowerCentralSeries Alg3 1) alg3_isNilpotent⟩

/-- Unconditional standing-hypothesis witness for the upper and lower central series of a
non-commutative nilpotent finite algebra on $\mathbf{B}$ (`Alg3`): $Z_2(\mathbf{B}) = \mathbf{B}$,
$\mathbf{B}_{(2)} = \{0\}$, and $\mathrm{class}(\mathbf{B}) = 2$. -/
theorem nonVacuity_upperSeries_alg3 :
    upperCentralSeries Alg3 2 = ⊤ ∧
    lowerCentralSeries Alg3 2 = ⊥ ∧
    nilpotenceClass Alg3 = 2 :=
  ⟨alg3_upperCentralSeries_two, alg3_lowerCentralSeries_two, alg3_nilpotenceClass.1⟩

end Counterexamples

end

end Papers.arxiv_2507_08976

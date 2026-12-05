module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Matthew Evans, "Nilpotent BCK-algebras",
   arXiv:2507.08976, https://arxiv.org/abs/2507.08976v3. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
public import Papers.arxiv_2507_08976.CentralSeries

/-!
# Concrete Examples of Subtractive, Nilpotent, and Non-Nilpotent BCK-Algebras

Formalizes the concrete BCK-algebra examples and class inclusion witnesses from C. Matthew Evans,
*Nilpotent BCK-algebras* (`arXiv:2507.08976`, v3, `Nilpotent_BCK-algebras__draft_2_.tex`,
Sections 2–5) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Table `\label{tab:3}`** (`Nilpotent_BCK-algebras__draft_2_.tex:174-184`): 3-element chain
  $\mathbf{M}_2$ (`ChainBCK 2`), its Cayley table (`m2_bckSub_table`), and
  `m2_paperMeet_two_one_ne_glb` showing $2 \wedge 1 = 0 \ne 1 = \mathrm{glb}\{1, 2\}$.
- **Example 3.6** (`\label{derived sub not ideal}`,
  `Nilpotent_BCK-algebras__draft_2_.tex:310, 357-402`): 5-element algebra $\mathbf{A}$ (`Alg1`),
  Hasse diagram `fig:A` (`alg1_hasse_order`), $[3, 2] = 0$ with $3 \wedge 2 = 0 < 2 = 2 \wedge 3$,
  $\wedge$-table `tab:alg1` (`alg1_paperMeet_table`), $\mathbf{A}' = \{0, 1, 2\}$ not an ideal,
  $\mathrm{DI}(\mathbf{A}) = \{0, 1, 2, 4\}$, $\mathbf{A}^{\mathrm{comm}} \cong \mathbf{M}_1$
  (`alg1CommToTwo`, `alg1CommFromTwo`, `alg1_commutativization_bijective`), and under the v3
  operation $x \wedge y = x \cdot (x \cdot y)$, $\mathbf{A}$ is a finite solvable non-nilpotent
  algebra (`alg1_isSolvable`, `alg1_not_isNilpotent`).
- **Examples 4.4 & 4.8** (`\label{big example}`,
  `Nilpotent_BCK-algebras__draft_2_.tex:504-580`): 8-element algebra $\mathbf{B}$ (`Alg3`),
  $S_1(\mathbf{B}) = Z_1(\mathbf{B}) = \{0, 1, 3, 4, 5, 7\}$ not an ideal
  (`alg3_upperCentralSeries_one_not_ideal`), central elements $\{0, 1, 4, 5\}$
  (`alg3_central_iff`), $\wedge$-table `tab:alg3` (`alg3_paperMeet_table`),
  $3 \wedge 6 = 1 \ne 2 = 6 \wedge 3$ (`alg3_paperMeet_three_six`), $\mathbf{B}_{(1)} = \{0, 1\}
  \subset Z_1(\mathbf{B})$ (`alg3_lowerCentralSeries_one_ssub_upperCentralSeries_one`),
  $\mathbf{B}_{(2)} = \{0\}$, $Z_2(\mathbf{B}) = \mathbf{B}$, and nilpotence class $2$.
- **Example 4.9** (`\label{Mn's}`, `Nilpotent_BCK-algebras__draft_2_.tex:582-618`): $(n+1)$-element
  chain BCK-algebra $\mathbf{M}_n$ (`ChainBCK n`), `poset_subtractiveBCKAlgebra_le_iff` (induced
  order on a poset with least element, `\cite[p. 29]{GL92}`), `poset_pseudoComm_eq` and
  `chainBCK_pseudoComm` ($[x, y] = 0$ if $y \le x$ and $x$ otherwise), Table `\label{tab:M3}`
  (`m3_bckSub_table`, `m3_paperMeet_table`), nilpotence of $\mathbf{M}_0$ (class $0$) and
  $\mathbf{M}_1$ (class $1$), $\mathbf{M}_3' = \{0, 1, 2\}$ (`m3_derivedSubalgebra_iff`), and
  under the v3 operation $x \wedge y = x \cdot (x \cdot y)$, $(\mathbf{M}_n)_{(k)} = \{x \mid x
  \le n - 1\}$ for all $k \ge 1$ (`mem_lowerCentralSeries_chainBCK`), so $\mathbf{M}_n$ ($n \ge 2$)
  is not nilpotent (`chainBCK_not_isNilpotent`), while $\mathbf{M}_2$ (`ChainBCK 2`) is a finite
  solvable non-nilpotent algebra (`chainBCK2_isSolvable`).
- **Example 4.11 & Section 4 inclusions** (`\label{unit interval}`,
  `Nilpotent_BCK-algebras__draft_2_.tex:626-629, 643-645`): unit interval $\mathbf{I} = [0, 1]$
  (`UnitIntervalBCK`), $\mathbf{I}_{(n)} = \mathbf{I}^{(n)} = [0, 1)$ for $n \ge 1$,
  non-solvability and non-nilpotence, embeddings $\mathbf{M}_n \hookrightarrow \mathbf{I}$
  (`chainBCKEmbed`), and strict class inclusions `strict_class_inclusions`.
- **Example 5.2** (`\label{infinite product}`,
  `Nilpotent_BCK-algebras__draft_2_.tex:703-723`): countable product
  $\mathbf{D} = \prod_{i=0}^\infty \mathbf{M}_{i+3}$ (`InfProdChainBCK`) — noting the line 721
  index typo in the source (correctly $[\alpha_{k+1}, \alpha_k] = \alpha_{k+1} \in
  \mathbf{D}_{(k+1)}$; `infProdSeq_succ_pseudoComm`) and that under v3 the factors
  $\mathbf{M}_{i+3}$ are already non-nilpotent (`chainBCK_not_isNilpotent`) — non-nilpotence
  (`infProdChainBCK_not_isNilpotent`), and pseudovariety remark
  (`contains_infProdChainBCK_of_contains_unitInterval`).
- **Non-vacuity witnesses**: `nonVacuity_contains_infProdChainBCK`,
  `nonVacuity_commutativization_universal`, and `nonVacuity_ascendingCentralSeries_reverse`.
-/

namespace Papers.arxiv_2507_08976

open SubtractiveBCKAlgebra

public section

section Example36

/-- Carrier of the 5-element BCK-algebra $\mathbf{A}$ in Example 3.6
(`Nilpotent_BCK-algebras__draft_2_.tex:357-402`, Table `\label{tab:alg1}`). -/
@[expose] def Alg1 : Type := Fin 5
instance instDecidableEqAlg1 : DecidableEq Alg1 := inferInstanceAs (DecidableEq (Fin 5))
instance instFintypeAlg1 : Fintype Alg1 := inferInstanceAs (Fintype (Fin 5))
instance instOfNatAlg1 (m : ℕ) : OfNat Alg1 m := inferInstanceAs (OfNat (Fin 5) m)

/-- Cayley table of $\mathbf{A}$ from Table `\label{tab:alg1}`
(`Nilpotent_BCK-algebras__draft_2_.tex:362-369`). -/
@[expose] def alg1Sub : Alg1 → Alg1 → Alg1
  | 0, _ => 0
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 0 | 1, 4 => 1
  | 2, 0 => 2 | 2, 1 => 2 | 2, 2 => 0 | 2, 3 => 0 | 2, 4 => 0
  | 3, 0 => 3 | 3, 1 => 3 | 3, 2 => 3 | 3, 3 => 0 | 3, 4 => 3
  | 4, 0 => 4 | 4, 1 => 4 | 4, 2 => 2 | 4, 3 => 2 | 4, 4 => 0

instance instSubtractiveBCKAlgebraAlg1 : SubtractiveBCKAlgebra Alg1 where
  zero := 0; le x y := alg1Sub x y = 0; bckSub := alg1Sub
  bckSub_trans x y z := by revert x y z; decide
  bckSub_bckSub_self x y := by revert x y; decide
  bckSub_self x := by revert x; decide
  zero_bckSub x := by revert x; decide
  bckSub_antisymm {x y} := by revert x y; decide
  le_iff_bckSub_eq_zero _ _ := Iff.rfl

instance instPartialOrderAlg1 : PartialOrder Alg1 :=
  SubtractiveBCKAlgebra.toPartialOrder Alg1
instance instDecidableRelAlg1 : DecidableRel (α := Alg1) (· ≤ ·) :=
  fun a b ↦ inferInstanceAs (Decidable (alg1Sub a b = 0))

/-- Hasse diagram order relations of Figure 1 (`\label{fig:A}`,
`Nilpotent_BCK-algebras__draft_2_.tex:381-400`): $0 \le 1, 2$; $1 \le 3$; $2 \le 3, 4$; with
$1, 2$ and $3, 4$ incomparable. -/
theorem alg1_hasse_order :
    (0 : Alg1) ≤ 1 ∧ (0 : Alg1) ≤ 2 ∧
    (1 : Alg1) ≤ 3 ∧ (2 : Alg1) ≤ 3 ∧ (2 : Alg1) ≤ 4 ∧
    ¬ ((1 : Alg1) ≤ 2) ∧ ¬ ((2 : Alg1) ≤ 1) ∧
    ¬ ((1 : Alg1) ≤ 4) ∧ ¬ ((3 : Alg1) ≤ 4) ∧ ¬ ((4 : Alg1) ≤ 3) := by decide

/-- Remark after Lemma `\ref{simple properties}` (`Nilpotent_BCK-algebras__draft_2_.tex:310`):
$[3, 2] = 0$, whereas $3 \wedge 2 \ne 2 \wedge 3$. -/
theorem alg1_pseudoComm_three_two :
    pseudoComm (3 : Alg1) 2 = 0 ∧ paperMeet (3 : Alg1) 2 ≠ paperMeet (2 : Alg1) 3 := by
  decide

/-- Remark after Lemma `\ref{simple properties}` (`Nilpotent_BCK-algebras__draft_2_.tex:310`):
$3 \wedge 2 = 0 < 2 = 2 \wedge 3$. -/
theorem alg1_pseudoComm_three_two_lt :
    paperMeet (3 : Alg1) 2 = 0 ∧ paperMeet (2 : Alg1) 3 = 2 ∧ (0 : Alg1) < 2 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [lt_iff_le_not_ge]; decide

/-- Verification of the $\wedge$-table of $\mathbf{A}$ in Table `\label{tab:alg1}`
(`Nilpotent_BCK-algebras__draft_2_.tex:371-378`) against `paperMeet`. -/
theorem alg1_paperMeet_table (x y : Alg1) :
    paperMeet x y = match x, y with
      | 0, _ => 0
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 1 | 1, 4 => 0
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 2 | 2, 3 => 2 | 2, 4 => 2
      | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => 3 | 3, 4 => 0
      | 4, 0 => 0 | 4, 1 => 0 | 4, 2 => 2 | 4, 3 => 2 | 4, 4 => 4 := by
  revert x y; decide

/-- Example 3.6 (`\label{derived sub not ideal}`, `Nilpotent_BCK-algebras__draft_2_.tex:358`):
$\mathbf{A}' = \{0, 1, 2\}$. -/
theorem alg1_derivedSubalgebra_iff (x : Alg1) :
    x ∈ derivedSubalgebra Alg1 ↔ x = 0 ∨ x = 1 ∨ x = 2 := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rw [derivedSubalgebra_def, commSubalgebra_def, BCKSubalgebra.mem_closure_iff] at hx
    induction hx with
    | basic h => rcases h with ⟨a, _, b, _, rfl⟩; revert a b; decide
    | zero => exact Or.inl rfl
    | bckSub _ _ iha ihb =>
      rcases iha with rfl | rfl | rfl <;> rcases ihb with rfl | rfl | rfl <;> decide
  · rintro (rfl | rfl | rfl)
    · exact (derivedSubalgebra Alg1).zero_mem
    · rw [derivedSubalgebra_def, commSubalgebra_def]
      exact BCKSubalgebra.subset_closure
        ⟨(1 : Alg1), Set.mem_univ _, (3 : Alg1), Set.mem_univ _, by decide⟩
    · rw [derivedSubalgebra_def, commSubalgebra_def]
      exact BCKSubalgebra.subset_closure
        ⟨(2 : Alg1), Set.mem_univ _, (3 : Alg1), Set.mem_univ _, by decide⟩

/-- Example 3.6 (`Nilpotent_BCK-algebras__draft_2_.tex:358`): $\mathbf{A}'$ is not an ideal of
$\mathbf{A}$ because $4 \cdot 2 = 2 \in \mathbf{A}'$ and $2 \in \mathbf{A}'$, yet
$4 \notin \mathbf{A}'$. -/
theorem alg1_derivedSubalgebra_not_ideal :
    bckSub (4 : Alg1) 2 ∈ derivedSubalgebra Alg1 ∧
      (2 : Alg1) ∈ derivedSubalgebra Alg1 ∧ (4 : Alg1) ∉ derivedSubalgebra Alg1 := by
  refine ⟨(alg1_derivedSubalgebra_iff _).2 (Or.inr (Or.inr rfl)),
    (alg1_derivedSubalgebra_iff _).2 (Or.inr (Or.inr rfl)), ?_⟩
  rw [alg1_derivedSubalgebra_iff]; decide

/-- Example 3.6 (`Nilpotent_BCK-algebras__draft_2_.tex:358`): The derived ideal is
$\mathrm{DI}(\mathbf{A}) = \{0, 1, 2, 4\}$. -/
theorem alg1_derivedIdeal_iff (x : Alg1) :
    x ∈ derivedIdeal Alg1 ↔ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 := by
  let I : BCKIdeal Alg1 :=
    { carrier := {y : Alg1 | y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 4}
      zero_mem' := Or.inl rfl
      mem_of_bckSub_mem' := by intro a b; revert a b; decide }
  have hle : derivedIdeal Alg1 ≤ I := by
    rw [derivedIdeal_def]
    apply BCKIdeal.closure_le
    intro y hy
    rcases (alg1_derivedSubalgebra_iff y).1 hy with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have h2 : (2 : Alg1) ∈ derivedIdeal Alg1 := by
    rw [derivedIdeal_def]
    exact BCKIdeal.subset_closure ((alg1_derivedSubalgebra_iff 2).2 (Or.inr (Or.inr rfl)))
  refine ⟨fun hx ↦ hle hx, ?_⟩
  rintro (rfl | rfl | rfl | rfl)
  · exact (derivedIdeal Alg1).zero_mem
  · rw [derivedIdeal_def]
    exact BCKIdeal.subset_closure ((alg1_derivedSubalgebra_iff 1).2 (Or.inr (Or.inl rfl)))
  · exact h2
  · exact (derivedIdeal Alg1).mem_of_bckSub_mem h2 h2

/-- Under the v3 operation $x \wedge y = x \cdot (x \cdot y)$, $\mathbf{A}$ (`Alg1`) is solvable
with $\mathbf{A}^{(2)} = \{0\}$, since $\mathbf{A}' = \{0, 1, 2\}$ and $[x, y] = 0$ for all
$x, y \in \{0, 1, 2\}$. -/
theorem alg1_isSolvable : IsSolvable Alg1 := by
  rw [isSolvable_iff]
  refine ⟨2, _root_.le_antisymm ?_ bot_le⟩
  rw [derivedSeries_succ, derivedSeries_one, commSubalgebra_def]
  apply BCKSubalgebra.closure_le
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have hx' : x = 0 ∨ x = 1 ∨ x = 2 := (alg1_derivedSubalgebra_iff x).1 hx
  have hy' : y = 0 ∨ y = 1 ∨ y = 2 := (alg1_derivedSubalgebra_iff y).1 hy
  clear hx hy
  rw [SetLike.mem_coe, BCKSubalgebra.mem_bot]
  revert x y hx' hy'; decide

/-- Under the v3 operation $x \wedge y = x \cdot (x \cdot y)$, $\mathbf{A}$ (`Alg1`) is not
nilpotent because $[1, 3] = 1$, so $1 \in \mathbf{A}_{(k)}$ for every $k \in \mathbb{N}$. -/
theorem alg1_not_isNilpotent : ¬ IsNilpotent Alg1 := by
  have hmem : ∀ k : ℕ, (1 : Alg1) ∈ lowerCentralSeries Alg1 k := by
    intro k
    induction k with
    | zero => rw [lowerCentralSeries_zero]; exact BCKSubalgebra.mem_top _
    | succ k ih =>
      rw [lowerCentralSeries_succ, commSubalgebra_def]
      have h13 : pseudoComm (1 : Alg1) 3 = 1 := by decide
      rw [← h13]
      exact BCKSubalgebra.subset_closure ⟨(1 : Alg1), ih, (3 : Alg1), Set.mem_univ _, rfl⟩
  intro hnil
  rcases (isNilpotent_iff_lowerCentralSeries Alg1).1 hnil with ⟨k, hk⟩
  have h1 : (1 : Alg1) ∈ lowerCentralSeries Alg1 k := hmem k
  rw [hk, BCKSubalgebra.mem_bot] at h1
  exact absurd h1 (by decide)

end Example36

section Examples44And48

/-- Carrier of the 8-element BCK-algebra $\mathbf{B}$ in Examples 4.4 and 4.8
(`Nilpotent_BCK-algebras__draft_2_.tex:504-580`, Table `\label{tab:alg3}`). -/
@[expose] def Alg3 : Type := Fin 8
instance instDecidableEqAlg3 : DecidableEq Alg3 := inferInstanceAs (DecidableEq (Fin 8))
instance instFintypeAlg3 : Fintype Alg3 := inferInstanceAs (Fintype (Fin 8))
instance instOfNatAlg3 (m : ℕ) : OfNat Alg3 m := inferInstanceAs (OfNat (Fin 8) m)

/-- Cayley table of $\mathbf{B}$ from Table `\label{tab:alg3}`
(`Nilpotent_BCK-algebras__draft_2_.tex:510-520`). -/
@[expose] def alg3Sub : Alg3 → Alg3 → Alg3
  | 0, _ => 0
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 0 | 1, 3 => 0 | 1, 4 => 1 | 1, 5 => 0 | 1, 6 => 0 | 1, 7 => 0
  | 2, 0 => 2 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 0 | 2, 4 => 2 | 2, 5 => 1 | 2, 6 => 0 | 2, 7 => 0
  | 3, 0 => 3 | 3, 1 => 1 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 3 | 3, 5 => 1 | 3, 6 => 1 | 3, 7 => 0
  | 4, 0 => 4 | 4, 1 => 4 | 4, 2 => 4 | 4, 3 => 4 | 4, 4 => 0 | 4, 5 => 0 | 4, 6 => 0 | 4, 7 => 0
  | 5, 0 => 5 | 5, 1 => 4 | 5, 2 => 4 | 5, 3 => 4 | 5, 4 => 1 | 5, 5 => 0 | 5, 6 => 0 | 5, 7 => 0
  | 6, 0 => 6 | 6, 1 => 5 | 6, 2 => 4 | 6, 3 => 4 | 6, 4 => 2 | 6, 5 => 1 | 6, 6 => 0 | 6, 7 => 0
  | 7, 0 => 7 | 7, 1 => 5 | 7, 2 => 5 | 7, 3 => 4 | 7, 4 => 3 | 7, 5 => 1 | 7, 6 => 1 | 7, 7 => 0

instance instSubtractiveBCKAlgebraAlg3 : SubtractiveBCKAlgebra Alg3 where
  zero := 0; le x y := alg3Sub x y = 0; bckSub := alg3Sub
  bckSub_trans x y z := by fin_cases x <;> fin_cases y <;> revert z <;> decide
  bckSub_bckSub_self x y := by revert x y; decide
  bckSub_self x := by revert x; decide
  zero_bckSub x := by revert x; decide
  bckSub_antisymm {x y} := by revert x y; decide
  le_iff_bckSub_eq_zero _ _ := Iff.rfl

/-- Example 4.4 (`\label{big example}`, `Nilpotent_BCK-algebras__draft_2_.tex:504`):
$\{x \in \mathbf{B} \mid \forall y \in \mathbf{B},\, [x, y] = 0\} = \{0, 1, 3, 4, 5, 7\}$. -/
theorem alg3_upperCentralGenSet_one_iff (x : Alg3) :
    x ∈ upperCentralGenSet Alg3 1 ↔
      x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 7 := by
  rw [mem_upperCentralGenSet]
  refine ⟨fun hx ↦ ?_, fun hx ys hys ↦ ?_⟩
  · have h : ∀ y : Alg3, pseudoComm x y = 0 := fun y ↦ hx [y] rfl
    clear hx; revert x h; decide
  · cases ys with
    | nil => simp at hys
    | cons y tl =>
      cases tl with
      | cons _ _ => simp at hys
      | nil =>
        simp only [iteratedPseudoComm_cons, iteratedPseudoComm_nil]
        revert x y hx; decide

/-- Example 4.4 (`Nilpotent_BCK-algebras__draft_2_.tex:504`):
$Z_1(\mathbf{B}) = \{0, 1, 3, 4, 5, 7\}$. -/
theorem alg3_upperCentralSeries_one_iff (x : Alg3) :
    x ∈ upperCentralSeries Alg3 1 ↔
      x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 7 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [upperCentralSeries_succ, BCKSubalgebra.mem_closure_iff] at hx
    induction hx with
    | basic h => exact (alg3_upperCentralGenSet_one_iff _).1 h
    | zero => exact Or.inl rfl
    | bckSub _ _ iha ihb =>
      rcases iha with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases ihb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [upperCentralSeries_succ]
    exact BCKSubalgebra.subset_closure ((alg3_upperCentralGenSet_one_iff x).2 hx)

/-- Example 4.4 (`Nilpotent_BCK-algebras__draft_2_.tex:506`): $Z_1(\mathbf{B})$ is not an ideal
because $2 \cdot 1 = 1 \in Z_1(\mathbf{B})$ and $1 \in Z_1(\mathbf{B})$, yet
$2 \notin Z_1(\mathbf{B})$. -/
theorem alg3_upperCentralSeries_one_not_ideal :
    bckSub (2 : Alg3) 1 ∈ upperCentralSeries Alg3 1 ∧
      (1 : Alg3) ∈ upperCentralSeries Alg3 1 ∧ (2 : Alg3) ∉ upperCentralSeries Alg3 1 := by
  refine ⟨(alg3_upperCentralSeries_one_iff _).2 (by decide),
    (alg3_upperCentralSeries_one_iff _).2 (by decide), ?_⟩
  rw [alg3_upperCentralSeries_one_iff]; decide

/-- Example 4.4 (`\label{big example}`, `Nilpotent_BCK-algebras__draft_2_.tex:504`): the central
elements of $\mathbf{B}$ are $\{0, 1, 4, 5\}$. -/
theorem alg3_central_iff (x : Alg3) :
    (∀ y : Alg3, paperMeet x y = paperMeet y x) ↔ x = 0 ∨ x = 1 ∨ x = 4 ∨ x = 5 := by
  revert x; decide

/-- Example 4.8 (`\label{big example2}`, `Nilpotent_BCK-algebras__draft_2_.tex:578`):
$\mathbf{B}$ is not commutative since $3 \wedge 6 = 1 \ne 2 = 6 \wedge 3$. -/
theorem alg3_paperMeet_three_six :
    paperMeet (3 : Alg3) 6 = 1 ∧ paperMeet (6 : Alg3) 3 = 2 ∧ (1 : Alg3) ≠ 2 := by
  decide

/-- Verification of the $\wedge$-table of $\mathbf{B}$ in Table `\label{tab:alg3}`
(`Nilpotent_BCK-algebras__draft_2_.tex:522-532`) against `paperMeet`. -/
theorem alg3_paperMeet_table (x y : Alg3) :
    paperMeet x y = match x, y with
      | 0, _ => 0
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 1
      | 1, 4 => 0 | 1, 5 => 1 | 1, 6 => 1 | 1, 7 => 1
      | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 2 | 2, 3 => 2
      | 2, 4 => 0 | 2, 5 => 1 | 2, 6 => 2 | 2, 7 => 2
      | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 1 | 3, 3 => 3
      | 3, 4 => 0 | 3, 5 => 1 | 3, 6 => 1 | 3, 7 => 3
      | 4, 0 => 0 | 4, 1 => 0 | 4, 2 => 0 | 4, 3 => 0
      | 4, 4 => 4 | 4, 5 => 4 | 4, 6 => 4 | 4, 7 => 4
      | 5, 0 => 0 | 5, 1 => 1 | 5, 2 => 1 | 5, 3 => 1
      | 5, 4 => 4 | 5, 5 => 5 | 5, 6 => 5 | 5, 7 => 5
      | 6, 0 => 0 | 6, 1 => 1 | 6, 2 => 2 | 6, 3 => 2
      | 6, 4 => 4 | 6, 5 => 5 | 6, 6 => 6 | 6, 7 => 6
      | 7, 0 => 0 | 7, 1 => 1 | 7, 2 => 1 | 7, 3 => 3
      | 7, 4 => 4 | 7, 5 => 5 | 7, 6 => 5 | 7, 7 => 7 := by
  revert x y; decide

/-- Example 4.8 (`Nilpotent_BCK-algebras__draft_2_.tex:578`): $\mathbf{B}_{(1)} = \{0, 1\}$. -/
theorem alg3_lowerCentralSeries_one_iff (x : Alg3) :
    x ∈ lowerCentralSeries Alg3 1 ↔ x = 0 ∨ x = 1 := by
  rw [lowerCentralSeries_one]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rw [derivedSubalgebra_def, commSubalgebra_def, BCKSubalgebra.mem_closure_iff] at hx
    induction hx with
    | basic h => rcases h with ⟨a, _, b, _, rfl⟩; revert a b; decide
    | zero => exact Or.inl rfl
    | bckSub _ _ iha ihb =>
      rcases iha with rfl | rfl <;> rcases ihb with rfl | rfl <;> decide
  · rintro (rfl | rfl)
    · exact (derivedSubalgebra Alg3).zero_mem
    · rw [derivedSubalgebra_def, commSubalgebra_def]
      exact BCKSubalgebra.subset_closure
        ⟨(2 : Alg3), Set.mem_univ _, (3 : Alg3), Set.mem_univ _, by decide⟩

/-- Example 4.8 (`\label{big example2}`, `Nilpotent_BCK-algebras__draft_2_.tex:578`):
$\mathbf{B}_{(1)} \subset Z_1(\mathbf{B})$ strictly, since $\mathbf{B}_{(1)} = \{0, 1\}$ and
$3 \in Z_1(\mathbf{B}) \setminus \mathbf{B}_{(1)}$. -/
theorem alg3_lowerCentralSeries_one_ssub_upperCentralSeries_one :
    lowerCentralSeries Alg3 1 < upperCentralSeries Alg3 1 := by
  rw [lt_iff_le_not_ge]
  refine ⟨fun x hx ↦ ?_, fun hle ↦ ?_⟩
  · rcases (alg3_lowerCentralSeries_one_iff x).1 hx with rfl | rfl
    · exact (alg3_upperCentralSeries_one_iff 0).2 (Or.inl rfl)
    · exact (alg3_upperCentralSeries_one_iff 1).2 (Or.inr (Or.inl rfl))
  · have h3 : (3 : Alg3) ∈ upperCentralSeries Alg3 1 :=
      (alg3_upperCentralSeries_one_iff 3).2 (Or.inr (Or.inr (Or.inl rfl)))
    have h3' := (alg3_lowerCentralSeries_one_iff 3).1 (hle h3)
    revert h3'; decide

/-- Example 4.8 (`Nilpotent_BCK-algebras__draft_2_.tex:578`): $\mathbf{B}_{(2)} = \{0\}$. -/
theorem alg3_lowerCentralSeries_two : lowerCentralSeries Alg3 2 = ⊥ := by
  apply _root_.le_antisymm _ bot_le
  rw [lowerCentralSeries_succ, commSubalgebra_def]
  apply BCKSubalgebra.closure_le
  rintro _ ⟨s, hs, y, hy, rfl⟩
  have hs' : s = 0 ∨ s = 1 := (alg3_lowerCentralSeries_one_iff s).1 hs
  clear hs hy; rw [SetLike.mem_coe, BCKSubalgebra.mem_bot]; revert s y hs'; decide

/-- Example 4.8 (`Nilpotent_BCK-algebras__draft_2_.tex:578`): $Z_2(\mathbf{B}) = \mathbf{B}$. -/
theorem alg3_upperCentralSeries_two : upperCentralSeries Alg3 2 = ⊤ :=
  upperCentralSeries_eq_top_of_lowerCentralSeries_eq_bot alg3_lowerCentralSeries_two

/-- Example 4.8 (`Nilpotent_BCK-algebras__draft_2_.tex:578`): $\mathbf{B}$ is nilpotent. -/
theorem alg3_isNilpotent : IsNilpotent Alg3 :=
  (isNilpotent_iff_lowerCentralSeries Alg3).2 ⟨2, alg3_lowerCentralSeries_two⟩

/-- Example 4.8 (`Nilpotent_BCK-algebras__draft_2_.tex:578`): $\mathbf{B}$ is nilpotent of class
$2$ and not commutative. -/
theorem alg3_nilpotenceClass : nilpotenceClass Alg3 = 2 ∧ ¬ IsCommutative Alg3 := by
  have hnc : ¬ IsCommutative Alg3 := fun hcomm ↦ by
    have hcm : paperMeet (2 : Alg3) 3 = paperMeet (3 : Alg3) 2 := by
      rw [paperMeet_eq_bckMeet_swap, paperMeet_eq_bckMeet_swap]
      exact hcomm 3 2
    have h0 : pseudoComm (2 : Alg3) 3 = 0 := pseudoComm_eq_zero_of_comm hcm
    revert h0; decide
  refine ⟨Nat.le_antisymm
    (nilpotenceClass_le_of_lowerCentralSeries_eq_bot alg3_lowerCentralSeries_two).2 ?_, hnc⟩
  by_contra hlt
  exact hnc ((isCommutative_iff_nilpotenceClass_le_one Alg3).2 ⟨alg3_isNilpotent, by omega⟩)

end Examples44And48

section Example49

private lemma poset_pseudoComm_eq {α : Type*} [PartialOrder α] [OrderBot α]
    [DecidableRel (α := α) (· ≤ ·)] {x y : α} (htot : x ≤ y ∨ y ≤ x) :
    @pseudoComm α (OrderBot.toSubtractiveBCKAlgebra α) x y = if y ≤ x then ⊥ else x := by
  let inst : SubtractiveBCKAlgebra α := OrderBot.toSubtractiveBCKAlgebra α
  by_cases hyx : y ≤ x
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hyx).elim)]
    exact @pseudoComm_eq_zero_of_le α inst x y hyx
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hyx h).elim)]
    have hxy : x ≤ y := htot.resolve_right hyx
    have hb1 : @bckSub α inst x y = ⊥ := ite_eq_left_iff.mpr (fun h ↦ (h hxy).elim)
    have hb2 : @bckSub α inst y x = y := ite_eq_right_iff.mpr (fun h ↦ (hyx h).elim)
    have hm1 : @paperMeet α inst x y = x := by
      rw [@paperMeet_def α inst, hb1]; exact @bckSub_zero α inst x
    have hm2 : @paperMeet α inst y x = ⊥ := by
      rw [@paperMeet_def α inst, hb2]; exact @bckSub_self α inst y
    rw [@pseudoComm_def α inst, hm1, hm2]; exact @bckSub_zero α inst x

/-- Example 4.9 (`\label{Mn's}`, `Nilpotent_BCK-algebras__draft_2_.tex:615`,
`\cite[p. 29]{GL92}`): any partial order $(P, \le)$ with a least element, equipped with
$x \cdot y = 0$ if $x \le y$ and $x$ otherwise (`OrderBot.toSubtractiveBCKAlgebra`), is a
BCK-algebra whose induced order coincides with $\le$. -/
theorem poset_subtractiveBCKAlgebra_le_iff (α : Type*) [PartialOrder α] [OrderBot α]
    [DecidableRel (α := α) (· ≤ ·)] (x y : α) :
    let inst := OrderBot.toSubtractiveBCKAlgebra α
    (@bckSub α inst x y = 0 ↔ x ≤ y) ∧
      (@LE.le α (@SubtractiveBCKAlgebra.toPartialOrder α inst).toLE x y ↔ x ≤ y) :=
  let inst := OrderBot.toSubtractiveBCKAlgebra α
  ⟨(@le_iff_bckSub_eq_zero α inst x y).symm, Iff.rfl⟩

/-- The $(n+1)$-element chain BCK-algebra $\mathbf{M}_n = \{0, 1, \dots, n\}$ from Example 4.9
(`Nilpotent_BCK-algebras__draft_2_.tex:582-618`). -/
@[expose] def ChainBCK (n : ℕ) : Type := Fin (n + 1)
instance instDecidableEqChainBCK (n : ℕ) : DecidableEq (ChainBCK n) :=
  inferInstanceAs (DecidableEq (Fin (n + 1)))
instance instFintypeChainBCK (n : ℕ) : Fintype (ChainBCK n) :=
  inferInstanceAs (Fintype (Fin (n + 1)))
instance instOfNatChainBCK (n m : ℕ) : OfNat (ChainBCK n) m :=
  inferInstanceAs (OfNat (Fin (n + 1)) m)
instance instLinearOrderChainBCK (n : ℕ) : LinearOrder (ChainBCK n) :=
  inferInstanceAs (LinearOrder (Fin (n + 1)))
instance instOrderBotChainBCK (n : ℕ) : OrderBot (ChainBCK n) :=
  inferInstanceAs (OrderBot (Fin (n + 1)))
instance instSubtractiveBCKAlgebraChainBCK (n : ℕ) :
    SubtractiveBCKAlgebra (ChainBCK n) :=
  OrderBot.toSubtractiveBCKAlgebra (ChainBCK n)

/-- Formula for the pseudocommutator on $\mathbf{M}_n$: $[x, y] = 0$ if $y \le x$ and
$[x, y] = x$ otherwise. -/
theorem chainBCK_pseudoComm (n : ℕ) (x y : ChainBCK n) :
    pseudoComm x y = if y ≤ x then 0 else x := poset_pseudoComm_eq (le_total x y)

/-- Verification of Table `\label{tab:3}` (`Nilpotent_BCK-algebras__draft_2_.tex:175-184`):
the Cayley table of the 3-element chain BCK-algebra $\mathbf{M}_2$. -/
theorem m2_bckSub_table :
    (bckSub (0 : ChainBCK 2) 0 = 0 ∧ bckSub (0 : ChainBCK 2) 1 = 0 ∧
      bckSub (0 : ChainBCK 2) 2 = 0) ∧
    (bckSub (1 : ChainBCK 2) 0 = 1 ∧ bckSub (1 : ChainBCK 2) 1 = 0 ∧
      bckSub (1 : ChainBCK 2) 2 = 0) ∧
    (bckSub (2 : ChainBCK 2) 0 = 2 ∧ bckSub (2 : ChainBCK 2) 1 = 2 ∧
      bckSub (2 : ChainBCK 2) 2 = 0) := by
  decide

/-- Section 2 (`Nilpotent_BCK-algebras__draft_2_.tex:174`): in $\mathbf{M}_2$,
$\mathrm{glb}\{1, 2\} = 1$ whereas $2 \wedge 1 = 2 \cdot (2 \cdot 1) = 0$. -/
theorem m2_paperMeet_two_one_ne_glb :
    IsGLB ({(1 : ChainBCK 2), 2} : Set (ChainBCK 2)) 1 ∧
      bckSub (2 : ChainBCK 2) 1 = 2 ∧
      paperMeet (2 : ChainBCK 2) 1 = 0 ∧
      ¬ IsGLB ({(1 : ChainBCK 2), 2} : Set (ChainBCK 2)) (paperMeet (2 : ChainBCK 2) 1) := by
  have hglb : IsGLB ({(1 : ChainBCK 2), 2} : Set (ChainBCK 2)) 1 := by
    refine ⟨?_, ?_⟩
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> decide
    · intro z hz
      exact hz (by simp)
  have h21 : bckSub (2 : ChainBCK 2) 1 = 2 := by decide
  have hmeet : paperMeet (2 : ChainBCK 2) 1 = 0 := by decide
  refine ⟨hglb, h21, hmeet, ?_⟩
  intro h0
  rw [hmeet] at h0
  have h10 : (1 : ChainBCK 2) ≤ 0 := h0.2 hglb.1
  revert h10; decide

/-- The trivial 1-element chain $\mathbf{M}_0$ is nilpotent of class $0$. -/
theorem chainBCK0_isNilpotent :
    IsNilpotent (ChainBCK 0) ∧ nilpotenceClass (ChainBCK 0) = 0 := by
  have hsub : Subsingleton (ChainBCK 0) := ⟨fun x y ↦ Fin.ext (by omega)⟩
  have h := (isNilpotent_and_nilpotenceClass_le_zero_iff (ChainBCK 0)).2 hsub
  exact ⟨h.1, Nat.eq_zero_of_le_zero h.2⟩

/-- The 2-element chain $\mathbf{M}_1$ is commutative and hence nilpotent of class $1$. -/
theorem chainBCK1_nilpotenceClass :
    IsNilpotent (ChainBCK 1) ∧ nilpotenceClass (ChainBCK 1) = 1 := by
  have hcomm : IsCommutative (ChainBCK 1) := by intro a b; fin_cases a <;> fin_cases b <;> rfl
  have hnt : Nontrivial (ChainBCK 1) := ⟨⟨0, 1, by decide⟩⟩
  exact (isCommutative_iff_nilpotenceClass_eq_one (ChainBCK 1)).1 hcomm

private lemma chainBCK_derivedSubalgebra_le {n : ℕ} {x : ChainBCK n}
    (hx : x ∈ derivedSubalgebra (ChainBCK n)) : x.val ≤ n - 1 := by
  rw [derivedSubalgebra_def, commSubalgebra_def, BCKSubalgebra.mem_closure_iff] at hx
  induction hx with
  | basic h =>
    rcases h with ⟨a, _, b, _, rfl⟩
    rw [chainBCK_pseudoComm]; split_ifs with hba
    · exact Nat.zero_le _
    · have hlt : a.val < b.val := Nat.lt_of_not_ge hba
      have hbn : b.val ≤ n := Nat.lt_succ_iff.1 b.isLt
      omega
  | zero => exact Nat.zero_le _
  | @bckSub u v _ _ ihu _ => exact Nat.le_trans (bckSub_le_self u v) ihu

/-- Lower central series of $\mathbf{M}_n$ (`\label{Mn's}`,
`Nilpotent_BCK-algebras__draft_2_.tex:582-618`): under the v3 operation
$x \wedge y = x \cdot (x \cdot y)$, for every $n \in \mathbb{N}$ and $k \ge 1$,
$(\mathbf{M}_n)_{(k)} = \{x \in \mathbf{M}_n \mid x \le n - 1\}$. -/
theorem mem_lowerCentralSeries_chainBCK {n k : ℕ} (hk : 1 ≤ k) (x : ChainBCK n) :
    x ∈ lowerCentralSeries (ChainBCK n) k ↔ x.val ≤ n - 1 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hmem1 : x ∈ lowerCentralSeries (ChainBCK n) 1 :=
      (lowerCentralSeries_isDescendingCentralSeries (ChainBCK n)).antitone hk hx
    rw [lowerCentralSeries_one] at hmem1
    exact chainBCK_derivedSubalgebra_le hmem1
  · by_cases hn0 : n = 0
    · subst hn0
      have hx0 : x = 0 := Fin.ext (by omega)
      rw [hx0]
      exact (lowerCentralSeries (ChainBCK 0) k).zero_mem
    · let topElem : ChainBCK n := ⟨n, Nat.lt_succ_self n⟩
      have hnot : ¬ topElem ≤ x := by change ¬ n ≤ x.val; omega
      have heq : pseudoComm x topElem = x := by
        rw [chainBCK_pseudoComm, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
      induction k, hk using Nat.le_induction with
      | base =>
        rw [lowerCentralSeries_one, derivedSubalgebra_def, commSubalgebra_def, ← heq]
        exact BCKSubalgebra.subset_closure ⟨x, Set.mem_univ _, topElem, Set.mem_univ _, rfl⟩
      | succ k _ ih =>
        rw [lowerCentralSeries_succ, commSubalgebra_def, ← heq]
        exact BCKSubalgebra.subset_closure ⟨x, ih, topElem, Set.mem_univ _, rfl⟩

/-- Verification of the $\cdot$-table of $\mathbf{M}_3$ in Table `\label{tab:M3}`
(`Nilpotent_BCK-algebras__draft_2_.tex:586-593`). -/
theorem m3_bckSub_table (x y : ChainBCK 3) :
    bckSub x y = match x, y with
      | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0
      | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 0 | 1, 3 => 0
      | 2, 0 => 2 | 2, 1 => 2 | 2, 2 => 0 | 2, 3 => 0
      | 3, 0 => 3 | 3, 1 => 3 | 3, 2 => 3 | 3, 3 => 0 := by
  revert x y; decide

/-- Verification of the $\wedge$-table of $\mathbf{M}_3$ in Table `\label{tab:M3}`
(`Nilpotent_BCK-algebras__draft_2_.tex:595-602`) against `paperMeet`. -/
theorem m3_paperMeet_table (x y : ChainBCK 3) :
    paperMeet x y = match x, y with
      | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 1
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 2 | 2, 3 => 2
      | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => 3 := by
  revert x y; decide

/-- Example 4.9 (`Nilpotent_BCK-algebras__draft_2_.tex:607`): $\mathbf{M}_3' = \{0, 1, 2\}$. -/
theorem m3_derivedSubalgebra_iff (x : ChainBCK 3) :
    x ∈ derivedSubalgebra (ChainBCK 3) ↔ x = 0 ∨ x = 1 ∨ x = 2 := by
  rw [← lowerCentralSeries_one, mem_lowerCentralSeries_chainBCK le_rfl x]
  constructor
  · intro hx
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd hx (by dsimp; omega)
  · rintro (rfl | rfl | rfl) <;> decide

/-- Under the v3 operation $x \wedge y = x \cdot (x \cdot y)$, $\mathbf{M}_n$ is not nilpotent
for any $n \ge 2$ because $1 \in (\mathbf{M}_n)_{(k)}$ for every $k \in \mathbb{N}$
(`mem_lowerCentralSeries_chainBCK`). -/
theorem chainBCK_not_isNilpotent {n : ℕ} (hn : 2 ≤ n) : ¬ IsNilpotent (ChainBCK n) := by
  intro hnil
  rcases (isNilpotent_iff_lowerCentralSeries (ChainBCK n)).1 hnil with ⟨k, hk⟩
  have hval : (1 : ChainBCK n).val = 1 := by
    change 1 % (n + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hmem : (1 : ChainBCK n) ∈ lowerCentralSeries (ChainBCK n) k := by
    cases k with
    | zero => rw [lowerCentralSeries_zero]; exact BCKSubalgebra.mem_top _
    | succ m =>
      exact (mem_lowerCentralSeries_chainBCK (Nat.succ_pos m) (1 : ChainBCK n)).2 (by omega)
  rw [hk, BCKSubalgebra.mem_bot] at hmem
  have h10 : (1 : ChainBCK n).val = (0 : ChainBCK n).val := congrArg Fin.val hmem
  have h0val : (0 : ChainBCK n).val = 0 := rfl
  omega

/-- Under the v3 operation $x \wedge y = x \cdot (x \cdot y)$, $\mathbf{M}_2$ (`ChainBCK 2`) is
solvable with $(\mathbf{M}_2)^{(2)} = \{0\}$ (and not nilpotent by
`chainBCK_not_isNilpotent`). -/
theorem chainBCK2_isSolvable : IsSolvable (ChainBCK 2) := by
  rw [isSolvable_iff]
  refine ⟨2, _root_.le_antisymm ?_ bot_le⟩
  rw [derivedSeries_succ, derivedSeries_one, commSubalgebra_def]
  apply BCKSubalgebra.closure_le
  rintro _ ⟨x, hx, y, hy, rfl⟩
  rw [SetLike.mem_coe, ← lowerCentralSeries_one, mem_lowerCentralSeries_chainBCK le_rfl] at hx hy
  rw [SetLike.mem_coe, BCKSubalgebra.mem_bot]
  revert x y hx hy; decide

end Example49

section Example36Commutativization

/-- Example 3.6 (`Nilpotent_BCK-algebras__draft_2_.tex:358-359`): forward isomorphism
$\mathbf{A}^{\mathrm{comm}} \to \mathbf{M}_1$. -/
def alg1CommToTwo : BCKHom (Commutativization Alg1) (ChainBCK 1) :=
  let φ : BCKHom Alg1 (ChainBCK 1) :=
    { toFun := fun x ↦ if x = 3 then 1 else 0
      map_zero' := rfl
      map_bckSub' := by intro a b; revert a b; decide }
  BCKIdeal.Quotient.lift (derivedIdeal Alg1) φ fun x hx ↦ by
    change φ x = 0
    rcases (alg1_derivedIdeal_iff x).1 hx with rfl | rfl | rfl | rfl <;> rfl

/-- Example 3.6: inverse isomorphism $\mathbf{M}_1 \to \mathbf{A}^{\mathrm{comm}}$ sending
$0 \mapsto [0]$ and $1 \mapsto [3]$. -/
def alg1CommFromTwo : BCKHom (ChainBCK 1) (Commutativization Alg1) where
  toFun b := if b = 0 then commutativizationMk Alg1 0 else commutativizationMk Alg1 3
  map_zero' := rfl
  map_bckSub' a b := by fin_cases a <;> fin_cases b <;> rfl

/-- Left inverse identity for the isomorphism $\mathbf{A}^{\mathrm{comm}} \cong \mathbf{M}_1$. -/
theorem alg1CommFromTwo_comp :
    alg1CommFromTwo.comp alg1CommToTwo = BCKHom.id (Commutativization Alg1) := by
  ext q
  rcases BCKIdeal.Quotient.mk_surjective (derivedIdeal Alg1) q with ⟨x, rfl⟩
  have hmem : ∀ y : Alg1, y ∈ derivedIdeal Alg1 →
      commutativizationMk Alg1 0 = commutativizationMk Alg1 y := fun y hy ↦ by
    rw [commutativizationMk_def]
    exact ((BCKIdeal.Quotient.mk_eq_zero_iff (derivedIdeal Alg1) y).2 hy).symm
  fin_cases x
  · rfl
  · exact hmem 1 ((alg1_derivedIdeal_iff 1).2 (Or.inr (Or.inl rfl)))
  · exact hmem 2 ((alg1_derivedIdeal_iff 2).2 (Or.inr (Or.inr (Or.inl rfl))))
  · rfl
  · exact hmem 4 ((alg1_derivedIdeal_iff 4).2 (Or.inr (Or.inr (Or.inr rfl))))

/-- Right inverse identity for the isomorphism $\mathbf{A}^{\mathrm{comm}} \cong \mathbf{M}_1$. -/
theorem alg1CommToTwo_comp : alg1CommToTwo.comp alg1CommFromTwo = BCKHom.id (ChainBCK 1) := by
  ext b; fin_cases b <;> rfl

/-- Example 3.6 (`Nilpotent_BCK-algebras__draft_2_.tex:358-359`): $\mathbf{A}^{\mathrm{comm}}$
is isomorphic to the 2-element commutative BCK-algebra $\mathbf{M}_1$. -/
theorem alg1_commutativization_bijective : Function.Bijective alg1CommToTwo :=
  Function.bijective_iff_has_inverse.2
    ⟨alg1CommFromTwo, DFunLike.congr_fun alg1CommFromTwo_comp,
      DFunLike.congr_fun alg1CommToTwo_comp⟩

end Example36Commutativization

section Example411

/-- The unit interval BCK-algebra $\mathbf{I} = [0, 1] \subseteq \mathbb{R}$ from Example 4.11
(`Nilpotent_BCK-algebras__draft_2_.tex:626-629`). -/
@[expose] def UnitIntervalBCK : Type := Set.Icc (0 : ℝ) 1
instance instPartialOrderUnitIntervalBCK : PartialOrder UnitIntervalBCK :=
  inferInstanceAs (PartialOrder (Set.Icc (0 : ℝ) 1))
instance instOrderBotUnitIntervalBCK : OrderBot UnitIntervalBCK where
  bot := ⟨0, ⟨le_rfl, zero_le_one⟩⟩; bot_le x := x.2.1
noncomputable instance instDecidableRelUnitIntervalBCK :
    DecidableRel (α := UnitIntervalBCK) (· ≤ ·) := by
  classical
  exact inferInstance
noncomputable instance instSubtractiveBCKAlgebraUnitIntervalBCK :
    SubtractiveBCKAlgebra UnitIntervalBCK := OrderBot.toSubtractiveBCKAlgebra UnitIntervalBCK

/-- Formula for the pseudocommutator on $\mathbf{I} = [0, 1]$: $[x, y] = 0$ if $y \le x$ and
$[x, y] = x$ otherwise. -/
theorem unitIntervalBCK_pseudoComm (x y : UnitIntervalBCK) :
    pseudoComm x y = if y ≤ x then 0 else x := poset_pseudoComm_eq (le_total (x.1 : ℝ) y.1)

private lemma unitIntervalBCK_mid_spec (x : UnitIntervalBCK) (hx : x.1 < 1) :
    ∃ mid : UnitIntervalBCK, mid.1 < 1 ∧ pseudoComm x mid = x := by
  let mid : UnitIntervalBCK := ⟨(x.1 + 1) / 2,
    ⟨div_nonneg (add_nonneg x.2.1 zero_le_one) zero_le_two,
      (div_le_one zero_lt_two).2 (by linarith)⟩⟩
  have hnot : ¬ mid ≤ x := by change ¬ (x.1 + 1) / 2 ≤ x.1; linarith
  exact ⟨mid, (div_lt_one zero_lt_two).2 (by linarith),
    by rw [unitIntervalBCK_pseudoComm, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]⟩

private lemma unitIntervalBCK_lowerCentralSeries_lt (n : ℕ) (hn : 1 ≤ n) {x : UnitIntervalBCK}
    (hx : x ∈ lowerCentralSeries UnitIntervalBCK n) : x.1 < 1 := by
  cases n with
  | zero => omega
  | succ k =>
    rw [lowerCentralSeries_succ, commSubalgebra_def, BCKSubalgebra.mem_closure_iff] at hx
    induction hx with
    | basic h =>
      rcases h with ⟨a, _, b, _, rfl⟩
      rw [unitIntervalBCK_pseudoComm]; split_ifs with hba
      · exact zero_lt_one
      · exact lt_of_lt_of_le (lt_of_not_ge hba) b.2.2
    | zero => exact zero_lt_one
    | @bckSub u v _ _ iha _ => exact lt_of_le_of_lt (bckSub_le_self u v) iha

/-- Example 4.11 (`Nilpotent_BCK-algebras__draft_2_.tex:628`): $\mathbf{I}_{(n)} = [0, 1)$ for
every $n \ge 1$. -/
theorem mem_lowerCentralSeries_unitIntervalBCK (n : ℕ) (hn : 1 ≤ n) (x : UnitIntervalBCK) :
    x ∈ lowerCentralSeries UnitIntervalBCK n ↔ x.1 < 1 := by
  refine ⟨unitIntervalBCK_lowerCentralSeries_lt n hn, fun hx ↦ ?_⟩
  let oneElem : UnitIntervalBCK := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  have hnot : ¬ oneElem ≤ x := not_le_of_gt hx
  have heq : pseudoComm x oneElem = x := by
    rw [unitIntervalBCK_pseudoComm, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
  induction n, hn using Nat.le_induction with
  | base =>
    rw [lowerCentralSeries_one, derivedSubalgebra_def, commSubalgebra_def, ← heq]
    exact BCKSubalgebra.subset_closure ⟨x, Set.mem_univ _, oneElem, Set.mem_univ _, rfl⟩
  | succ k _ ih =>
    rw [lowerCentralSeries_succ, commSubalgebra_def, ← heq]
    exact BCKSubalgebra.subset_closure ⟨x, ih, oneElem, Set.mem_univ _, rfl⟩

/-- Example 4.11 (`Nilpotent_BCK-algebras__draft_2_.tex:627`): For every $n \ge 1$,
$\mathbf{I}^{(n)} = [0, 1)$. -/
theorem mem_derivedSeries_unitIntervalBCK (n : ℕ) (hn : 1 ≤ n) (x : UnitIntervalBCK) :
    x ∈ derivedSeries UnitIntervalBCK n ↔ x.1 < 1 := by
  induction n, hn using Nat.le_induction generalizing x with
  | base =>
    rw [derivedSeries_one, ← lowerCentralSeries_one]
    exact mem_lowerCentralSeries_unitIntervalBCK 1 le_rfl x
  | succ k hk ih =>
    refine ⟨fun hx ↦ (mem_lowerCentralSeries_unitIntervalBCK (k + 1) (by omega) x).1
      (derivedSeries_le_lowerCentralSeries UnitIntervalBCK (k + 1) hx), fun hx ↦ ?_⟩
    rcases unitIntervalBCK_mid_spec x hx with ⟨mid, hmid1, heq⟩
    rw [derivedSeries_succ, commSubalgebra_def, ← heq]
    exact BCKSubalgebra.subset_closure ⟨x, (ih x).2 hx, mid, (ih mid).2 hmid1, rfl⟩

/-- Example 4.11 (`Nilpotent_BCK-algebras__draft_2_.tex:627`): $\mathbf{I}$ is not solvable. -/
theorem unitIntervalBCK_not_isSolvable : ¬ IsSolvable UnitIntervalBCK := by
  intro h
  rw [isSolvable_iff] at h
  rcases h with ⟨n, hn⟩
  let half : UnitIntervalBCK := ⟨1 / 2, ⟨div_nonneg zero_le_one zero_le_two,
    (div_le_one zero_lt_two).2 one_le_two⟩⟩
  have hne0 : half.1 ≠ 0 := by change (1 : ℝ) / 2 ≠ 0; norm_num
  cases n with
  | zero =>
    have hmem : half ∈ derivedSeries UnitIntervalBCK 0 := by
      rw [derivedSeries_zero]; exact BCKSubalgebra.mem_top _
    rw [hn, BCKSubalgebra.mem_bot] at hmem; exact hne0 (congrArg Subtype.val hmem)
  | succ k =>
    have hmem : half ∈ derivedSeries UnitIntervalBCK (k + 1) :=
      (mem_derivedSeries_unitIntervalBCK (k + 1) (by omega) half).2
        ((div_lt_one zero_lt_two).2 one_lt_two)
    rw [hn, BCKSubalgebra.mem_bot] at hmem; exact hne0 (congrArg Subtype.val hmem)

/-- Example 4.11 (`Nilpotent_BCK-algebras__draft_2_.tex:627-628`): $\mathbf{I}$ is not
nilpotent. -/
theorem unitIntervalBCK_not_isNilpotent : ¬ IsNilpotent UnitIntervalBCK :=
  fun h ↦ unitIntervalBCK_not_isSolvable h.isSolvable

private lemma posetSub_of_le {α : Type*} [PartialOrder α] [OrderBot α]
    [DecidableRel (α := α) (· ≤ ·)] {x y : α} (h : x ≤ y) : OrderBot.posetSub α x y = ⊥ :=
  ite_eq_left_iff.mpr (fun hnot ↦ (hnot h).elim)

private lemma posetSub_of_not_le {α : Type*} [PartialOrder α] [OrderBot α]
    [DecidableRel (α := α) (· ≤ ·)] {x y : α} (h : ¬ x ≤ y) : OrderBot.posetSub α x y = x :=
  ite_eq_right_iff.mpr (fun hle ↦ (h hle).elim)

/-- Underlying map $k \mapsto k / (n + 1)$ embedding $\mathbf{M}_n$ into $\mathbf{I} = [0, 1]$. -/
@[expose] noncomputable def chainBCKEmbedFun (n : ℕ) (k : ChainBCK n) : UnitIntervalBCK :=
  ⟨(k.val : ℝ) / ((n + 1 : ℕ) : ℝ),
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_one (Nat.cast_pos.2 (Nat.succ_pos n))).2
        (Nat.cast_le.2 (Nat.le_of_lt k.isLt))⟩⟩

/-- Example 4.11 (`Nilpotent_BCK-algebras__draft_2_.tex:628`): For every $n \in \mathbb{N}$,
$\mathbf{I}$ contains an isomorphic copy of $\mathbf{M}_n$ via $k \mapsto k / (n + 1)$. -/
noncomputable def chainBCKEmbed (n : ℕ) : BCKHom (ChainBCK n) UnitIntervalBCK where
  toFun := chainBCKEmbedFun n
  map_zero' := by
    apply Subtype.ext; change ((0 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) = (0 : ℝ); simp
  map_bckSub' x y := by
    apply Subtype.ext
    change ((OrderBot.posetSub (ChainBCK n) x y).val : ℝ) / ((n + 1 : ℕ) : ℝ) =
      (OrderBot.posetSub UnitIntervalBCK (chainBCKEmbedFun n x) (chainBCKEmbedFun n y)).val
    by_cases hxy : x ≤ y
    · have hxy' : chainBCKEmbedFun n x ≤ chainBCKEmbedFun n y :=
        Subtype.mk_le_mk.2 (div_le_div_of_nonneg_right (Nat.cast_le.2 hxy) (Nat.cast_nonneg _))
      rw [posetSub_of_le hxy, posetSub_of_le hxy']
      change ((0 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) = (0 : ℝ); simp
    · have hxy' : ¬ chainBCKEmbedFun n x ≤ chainBCKEmbedFun n y := fun hle ↦ hxy <|
        Nat.cast_le.1 <| (div_le_div_iff_of_pos_right (Nat.cast_pos.2 (Nat.succ_pos n))).1
          (Subtype.mk_le_mk.1 hle)
      rw [posetSub_of_not_le hxy, posetSub_of_not_le hxy']; rfl

theorem chainBCKEmbed_injective (n : ℕ) : Function.Injective (chainBCKEmbed n) := by
  intro x y hxy
  have hv := congrArg Subtype.val hxy
  dsimp [chainBCKEmbed, chainBCKEmbedFun] at hv
  exact Fin.ext (Nat.cast_injective
    ((div_left_inj₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n))).1 hv))

/-- Section 4 (`Nilpotent_BCK-algebras__draft_2_.tex:643-645`): strict inclusions
$\mathrm{Commutative\ BCK} \subset \mathrm{Nilpotent\ BCK} \subseteq \mathrm{Solvable\ BCK}
\subset \mathrm{BCK}$, witnessed by $\mathbf{B}$ (`Alg3`) and $\mathbf{I}$
(`UnitIntervalBCK`). -/
theorem strict_class_inclusions.{u} :
    (∀ (A : Type u) [SubtractiveBCKAlgebra A], IsCommutative A → IsNilpotent A) ∧
    (IsNilpotent Alg3 ∧ ¬ IsCommutative Alg3) ∧
    (∀ (A : Type u) [SubtractiveBCKAlgebra A], IsNilpotent A → IsSolvable A) ∧
    ¬ IsSolvable UnitIntervalBCK :=
  ⟨fun A _ hcomm ↦ ((isCommutative_iff_nilpotenceClass_le_one A).1 hcomm).1,
    ⟨alg3_isNilpotent, alg3_nilpotenceClass.2⟩,
    fun _ _ hnil ↦ hnil.isSolvable,
    unitIntervalBCK_not_isSolvable⟩

end Example411

section Example52

/-- Infinite product $\mathbf{D} = \prod_{i=0}^\infty \mathbf{M}_{i+3}$ of chain BCK-algebras
from Example 5.2 (`Nilpotent_BCK-algebras__draft_2_.tex:705-723`). -/
@[expose] def InfProdChainBCK : Type := ∀ i : ℕ, ChainBCK (i + 3)
instance instSubtractiveBCKAlgebraInfProdChainBCK : SubtractiveBCKAlgebra InfProdChainBCK :=
  Pi.instSubtractiveBCKAlgebra

/-- Sequence $\alpha_k \in \mathbf{D}$ with $\alpha_0 = (3, 4, 5, 6, \dots)$,
$\alpha_1 = (2, 3, 4, 5, \dots)$, and in general $\alpha_k(i) = (i + 3) - k$. -/
@[expose] def infProdSeq (k : ℕ) : InfProdChainBCK := fun i ↦ ⟨(i + 3) - k, by omega⟩

/-- Example 5.2 (`Nilpotent_BCK-algebras__draft_2_.tex:715-721`):
$[\alpha_{k+1}, \alpha_k] = \alpha_{k+1}$ in $\mathbf{D}$. -/
theorem infProdSeq_succ_pseudoComm :
    ∀ k : ℕ, pseudoComm (infProdSeq (k + 1)) (infProdSeq k) = infProdSeq (k + 1) := by
  intro k
  funext i
  change pseudoComm (infProdSeq (k + 1) i) (infProdSeq k i) = infProdSeq (k + 1) i
  rw [chainBCK_pseudoComm]
  by_cases hle : i + 3 ≤ k
  · have hle' : infProdSeq k i ≤ infProdSeq (k + 1) i := by
      change (i + 3) - k ≤ (i + 3) - (k + 1); omega
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hle').elim)]
    exact Fin.ext (by change 0 = (i + 3) - (k + 1); omega)
  · have hnot : ¬ infProdSeq k i ≤ infProdSeq (k + 1) i := by
      change ¬ (i + 3) - k ≤ (i + 3) - (k + 1); omega
    rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]

/-- For every $k \ge 1$, $[\alpha_k, \alpha_0] = \alpha_k$ in $\mathbf{D}$. -/
theorem infProdSeq_pseudoComm_zero :
    ∀ {k : ℕ}, 1 ≤ k → pseudoComm (infProdSeq k) (infProdSeq 0) = infProdSeq k := by
  intro k hk
  funext i
  change pseudoComm (infProdSeq k i) (infProdSeq 0 i) = infProdSeq k i
  rw [chainBCK_pseudoComm]
  have hnot : ¬ infProdSeq 0 i ≤ infProdSeq k i := by
    change ¬ (i + 3) - 0 ≤ (i + 3) - k
    omega
  rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]

/-- Every $\alpha_n$ with $n \ge 1$ lies in every term $\mathbf{D}_{(k)}$ of the lower central
series of $\mathbf{D}$. -/
theorem infProdSeq_mem_lowerCentralSeries :
    ∀ (k n : ℕ), 1 ≤ n → infProdSeq n ∈ lowerCentralSeries InfProdChainBCK k := by
  intro k n hn
  induction k with
  | zero =>
    rw [lowerCentralSeries_zero]
    exact BCKSubalgebra.mem_top _
  | succ k ih =>
    rw [lowerCentralSeries_succ, commSubalgebra_def, ← infProdSeq_pseudoComm_zero hn]
    exact BCKSubalgebra.subset_closure ⟨infProdSeq n, ih, infProdSeq 0, Set.mem_univ _, rfl⟩

/-- Diagonal membership $\alpha_k \in \mathbf{D}_{(k)}$ for all $k \in \mathbb{N}$. -/
theorem infProdSeq_diag_mem_lowerCentralSeries :
    ∀ k : ℕ, infProdSeq k ∈ lowerCentralSeries InfProdChainBCK k
  | 0 => by rw [lowerCentralSeries_zero]; exact BCKSubalgebra.mem_top _
  | k + 1 => infProdSeq_mem_lowerCentralSeries (k + 1) (k + 1) (by omega)

/-- Example 5.2 (`Nilpotent_BCK-algebras__draft_2_.tex:705-723`):
$\mathbf{D} = \prod_{i=0}^\infty \mathbf{M}_{i+3}$ is not nilpotent because $\mathbf{D}_{(k)} \ne
\{0\}$ for all $k \in \mathbb{N}$. -/
theorem infProdChainBCK_not_isNilpotent : ¬ IsNilpotent InfProdChainBCK := by
  intro hnil
  rcases (isNilpotent_iff_lowerCentralSeries InfProdChainBCK).1 hnil with ⟨k, hk⟩
  have hmem : infProdSeq 1 ∈ lowerCentralSeries InfProdChainBCK k :=
    infProdSeq_mem_lowerCentralSeries k 1 le_rfl
  rw [hk, BCKSubalgebra.mem_bot] at hmem
  have hv := congrArg (fun f : InfProdChainBCK ↦ (f 0).val) hmem
  change (0 + 3) - 1 = 0 at hv; omega

/-- Pseudovariety non-variety remark (`Nilpotent_BCK-algebras__draft_2_.tex:703`): any class of
BCK-algebras containing $\mathbf{I}$ (`UnitIntervalBCK`) and closed under isomorphic copies of
subalgebras and countable direct products contains $\mathbf{D} = \prod_{i=0}^\infty
\mathbf{M}_{i+3}$ (`InfProdChainBCK`), which is not nilpotent. -/
theorem contains_infProdChainBCK_of_contains_unitInterval
    (P : ∀ (X : Type) [SubtractiveBCKAlgebra X], Prop)
    (hI : P UnitIntervalBCK)
    (hSub : ∀ {X Y : Type} [SubtractiveBCKAlgebra X] [SubtractiveBCKAlgebra Y]
      (f : BCKHom X Y), Function.Injective f → P Y → P X)
    (hProd : ∀ (C : ℕ → Type) [∀ i, SubtractiveBCKAlgebra (C i)],
      (∀ i, P (C i)) → P (∀ i, C i)) :
    P InfProdChainBCK ∧ ¬ IsNilpotent InfProdChainBCK :=
  ⟨hProd (fun i ↦ ChainBCK (i + 3))
      (fun i ↦ hSub (chainBCKEmbed (i + 3)) (chainBCKEmbed_injective (i + 3)) hI),
   infProdChainBCK_not_isNilpotent⟩

/-- Unconditional non-vacuity witness for `contains_infProdChainBCK_of_contains_unitInterval`
using the positive implicative BCK-algebra variety $P(X) := (\forall x, y \in X,\,
(x \cdot y) \cdot y = x \cdot y)$, which contains $\mathbf{I}$ (`UnitIntervalBCK`), is closed
under subalgebras and countable products, contains $\mathbf{D}$ (`InfProdChainBCK`), and
excludes $\mathbf{A}$ (`Alg1`). -/
theorem nonVacuity_contains_infProdChainBCK :
    let P : ∀ (X : Type) [SubtractiveBCKAlgebra X], Prop :=
      fun X _ ↦ ∀ x y : X, bckSub (bckSub x y) y = bckSub x y
    P UnitIntervalBCK ∧
    (∀ {X Y : Type} [SubtractiveBCKAlgebra X] [SubtractiveBCKAlgebra Y]
      (f : BCKHom X Y), Function.Injective f → P Y → P X) ∧
    (∀ (C : ℕ → Type) [∀ i, SubtractiveBCKAlgebra (C i)],
      (∀ i, P (C i)) → P (∀ i, C i)) ∧
    P InfProdChainBCK ∧ ¬ IsNilpotent InfProdChainBCK ∧ ¬ P Alg1 := by
  let P : ∀ (X : Type) [SubtractiveBCKAlgebra X], Prop :=
    fun X _ ↦ ∀ x y : X, bckSub (bckSub x y) y = bckSub x y
  have hI : P UnitIntervalBCK := fun x y ↦ by
    by_cases hxy : x ≤ y
    · change bckSub (OrderBot.posetSub UnitIntervalBCK x y) y =
        OrderBot.posetSub UnitIntervalBCK x y
      rw [posetSub_of_le hxy]
      exact zero_bckSub y
    · change OrderBot.posetSub UnitIntervalBCK (OrderBot.posetSub UnitIntervalBCK x y) y =
        OrderBot.posetSub UnitIntervalBCK x y
      rw [posetSub_of_not_le hxy, posetSub_of_not_le hxy]
  have hSub : ∀ {X Y : Type} [SubtractiveBCKAlgebra X] [SubtractiveBCKAlgebra Y]
      (f : BCKHom X Y), Function.Injective f → P Y → P X := by
    intro X Y _ _ f hf hY x y
    apply hf
    simp only [f.map_bckSub]
    exact hY (f x) (f y)
  have hProd : ∀ (C : ℕ → Type) [∀ i, SubtractiveBCKAlgebra (C i)],
      (∀ i, P (C i)) → P (∀ i, C i) := by
    intro C _ hC x y
    funext i
    simp only [SubtractiveBCKAlgebra.pi_bckSub_apply]
    exact hC i (x i) (y i)
  have hres := contains_infProdChainBCK_of_contains_unitInterval P hI hSub hProd
  have hnot : ¬ P Alg1 := fun h ↦ by
    have h42 := h 4 2
    revert h42; decide
  exact ⟨hI, hSub, hProd, hres.1, hres.2, hnot⟩

end Example52

section NonVacuityWitnesses

/-- Unconditional non-vacuity witness for Theorem `\ref{universal prop}`
(`commutativization_universal`, `Nilpotent_BCK-algebras__draft_2_.tex:410-412`) on the
non-commutative 5-element algebra $\mathbf{A}$ (`Alg1`) and the commutative 2-element algebra
$\mathbf{M}_1$ (`ChainBCK 1`). -/
theorem nonVacuity_commutativization_universal :
    IsCommutative (ChainBCK 1) ∧
    ∃ φ : BCKHom Alg1 (ChainBCK 1),
      φ 3 = 1 ∧
      ∃! ψ : BCKHom (Commutativization Alg1) (ChainBCK 1),
        ∀ x : Alg1, ψ (commutativizationMk Alg1 x) = φ x := by
  have hC : IsCommutative (ChainBCK 1) := by intro a b; fin_cases a <;> fin_cases b <;> rfl
  refine ⟨hC, alg1CommToTwo.comp (commutativizationMk Alg1), rfl,
    commutativization_universal hC _⟩

/-- Unconditional non-vacuity witness for `IsAscendingCentralSeries.reverse` and
`IsDescendingCentralSeries` on the non-commutative nilpotent 8-element algebra $\mathbf{B}$
(`Alg3`) of class $2$. -/
theorem nonVacuity_ascendingCentralSeries_reverse :
    ∃ (seq : ℕ → BCKSubalgebra Alg3),
      IsAscendingCentralSeries Alg3 seq ∧
      seq 2 = ⊤ ∧
      IsDescendingCentralSeries Alg3 (fun k ↦ seq (2 - k)) ∧
      seq (2 - 2) = ⊥ := by
  let seq : ℕ → BCKSubalgebra Alg3 := fun k ↦ lowerCentralSeries Alg3 (2 - k)
  have hasc : IsAscendingCentralSeries Alg3 seq :=
    (lowerCentralSeries_isDescendingCentralSeries Alg3).reverse alg3_lowerCentralSeries_two
  have h2 : seq 2 = ⊤ := by simp only [seq, Nat.sub_self, lowerCentralSeries_zero]
  exact ⟨seq, hasc, h2, hasc.reverse h2, hasc.zero_eq⟩

end NonVacuityWitnesses

end

end Papers.arxiv_2507_08976

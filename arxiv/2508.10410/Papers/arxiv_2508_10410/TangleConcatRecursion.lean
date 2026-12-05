module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franck Ramaharo, "The bracket polynomial of
   the Celtic link shadow $CK_4^{2n}$", arXiv:2508.10410, https://arxiv.org/abs/2508.10410.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10410.FourTangle
public import Papers.arxiv_2508_10410.CelticRecursion
import TauCeti.KnotTheory.PDCode.Basic
import TauCeti.KnotTheory.PDCode.VertexResolution
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bilinear 4-Tangle Concatenation, Table 2, Lemmas 4.2–4.4, and Theorem 4.5

Formalization of the multiplicative structure of the 4-strand diagram monoid $\mathcal{K}_4$
(Table 2 `\label{tab:celticstatestable}`), the recursive state decompositions of $G_n$
(Lemma 4.2 `\label{eq:Tn1}` and Lemma 4.3 `\label{eq:matrixdefinition}`), the numerator closure
formula (Lemma 4.4 `\label{eq:closuredefinition}`), and the main tangle-to-knot bracket identity
$\langle \overline{G_n} \rangle = (x + 1)^2 \langle \mathit{CK}_4^{2n} \rangle$
(Theorem 4.5 `\label{thm:bracketrelation}`) of Franck Ramaharo, *The bracket
polynomial of the Celtic link shadow $CK_4^{2n}$* (`arXiv:2508.10410`).

## Main definitions

* `Papers.arxiv_2508_10410.basisConcat` and `basisConcatLoopCount`: product $g g'$ in
  $\mathcal{K}_4$ and closed internal circle count formed at the interface.
* `Papers.arxiv_2508_10410.IsPlanarTangle`: predicate asserting that every smoothed state of a
  4-tangle reduces to a crossingless basis element $g_i \in \mathcal{K}_4$.

## Main results

* `Papers.arxiv_2508_10410.FourTangle.coeff_concat`: bilinear expansion of
  $(T T').\mathrm{coeff}$ in terms of $T.\mathrm{coeff}$ and $T'.\mathrm{coeff}$.
* `Papers.arxiv_2508_10410.basisConcat_table2_entries`: verification of the $8 \times 14$
  multiplication table for $g_i g_{i_j}$.
* `Papers.arxiv_2508_10410.fundamentalTangle_iterConcat_bracketVec_succ` and
  `fundamentalTangle_iterConcat_bracketVec`: Lemma 4.2 and Lemma 4.3
  (`\label{eq:matrixdefinition}`, $A_n = M^n A_0$).
* `Papers.arxiv_2508_10410.shadowBracket_closure_of_planar` and
  `shadowBracket_fundamentalTangle_iterConcat_closure`: Lemma 4.4.
* `Papers.arxiv_2508_10410.shadowBracket_fundamentalTangle_iterConcat_closure_eq_celtic`:
  Theorem 4.5:
  $\langle \overline{G_{n+1}} \rangle = (x + 1)^2 \langle \mathit{CK}_4^{2(n+1)} \rangle$ for all
  $n \ge 0$.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2508_10410

open TauCeti TauCeti.PDCode Equiv Equiv.Perm Polynomial Matrix

section BasisProduct

/-- Boundary equivalence gluing the bottom endpoints `{4, 5, 6, 7}` of a top 4-tangle (`j ↦ 7 - j`)
to the top endpoints `{0, 1, 2, 3}` of a bottom 4-tangle (`j ↦ j`), while preserving the outer
8 endpoints `Fin 8`. -/
def basisConcatEquiv : Fin 8 ⊕ (Fin 4 ⊕ Fin 4) ≃ Fin 8 ⊕ Fin 8 where
  toFun
    | .inl b => if hb : b.val < 4 then .inl b else .inr b
    | .inr (.inl j) => .inl ⟨7 - j.val, by omega⟩
    | .inr (.inr j) => .inr ⟨j.val, by omega⟩
  invFun
    | .inl b => if hb : b.val < 4 then .inl b else .inr (.inl ⟨7 - b.val, by omega⟩)
    | .inr b => if hb : b.val < 4 then .inr (.inr ⟨b.val, by omega⟩) else .inl b
  left_inv z := by
    rcases z with b | (j | j)
    · by_cases hb : b.val < 4 <;> simp [hb]
    · have hnot : ¬ (7 - j.val < 4) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp only; omega))
    · simp [j.isLt]
  right_inv z := by
    rcases z with b | b
    · by_cases hb : b.val < 4
      · simp [hb]
      · simp only [hb, ↓reduceDIte]
        exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
    · by_cases hb : b.val < 4
      · simp [hb]
      · simp [hb]

/-- Interface involution pairing `.inl j ↔ .inr j` on `Fin 4 ⊕ Fin 4`. -/
def interfaceInvolution : Perm (Fin 4 ⊕ Fin 4) := Equiv.sumComm (Fin 4) (Fin 4)

theorem interfaceInvolution_apply_apply (x : Fin 4 ⊕ Fin 4) :
    interfaceInvolution (interfaceInvolution x) = x := by
  rcases x with j | j <;> rfl

theorem interfaceInvolution_ne (x : Fin 4 ⊕ Fin 4) :
    interfaceInvolution x ≠ x := by
  rcases x with j | j <;> simp [interfaceInvolution]

/-- Product $g_1 g_2$ of two boundary matchings in the 4-strand diagram monoid $\mathcal{K}_4$. -/
def basisConcat (g₁ g₂ : PerfectMatching (Fin 8)) : PerfectMatching (Fin 8) :=
  glueMatching (congrPM basisConcatEquiv.symm (sumPerfectMatching g₁ g₂))
    interfaceInvolution interfaceInvolution_apply_apply interfaceInvolution_ne

/-- Number of closed internal circles formed when concatenating $g_1$ above $g_2$. -/
def basisConcatLoopCount (g₁ g₂ : PerfectMatching (Fin 8)) : ℕ :=
  glueLoopCount (Sum.elim (fun j : Fin 4 ↦ j.val) (fun j : Fin 4 ↦ j.val + 4))
    (congrPM basisConcatEquiv.symm (sumPerfectMatching g₁ g₂)) interfaceInvolution

/-- $14 \times 14$ multiplication table of indices in `Fin 14` for
`basisConcat (basisG i) (basisG j)` in the 4-strand diagram monoid $\mathcal{K}_4$. -/
def basisConcatIdxTable : Matrix (Fin 14) (Fin 14) (Fin 14) :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],
    ![1, 1, 5, 10, 1, 5, 11, 13, 10, 11, 10, 11, 10, 13],
    ![2, 4, 2, 7, 4, 2, 2, 7, 8, 9, 8, 9, 4, 7],
    ![3, 10, 6, 3, 12, 11, 6, 3, 10, 11, 10, 11, 12, 10],
    ![4, 4, 2, 8, 4, 2, 9, 7, 8, 9, 8, 9, 8, 7],
    ![5, 1, 5, 13, 1, 5, 5, 13, 10, 11, 10, 11, 1, 13],
    ![6, 12, 6, 3, 12, 6, 6, 3, 10, 11, 10, 11, 12, 3],
    ![7, 8, 2, 7, 4, 9, 2, 7, 8, 9, 8, 9, 4, 8],
    ![8, 8, 9, 8, 8, 9, 9, 8, 8, 9, 8, 9, 8, 8],
    ![9, 8, 9, 8, 8, 9, 9, 8, 8, 9, 8, 9, 8, 8],
    ![10, 10, 11, 10, 10, 11, 11, 10, 10, 11, 10, 11, 10, 10],
    ![11, 10, 11, 10, 10, 11, 11, 10, 10, 11, 10, 11, 10, 10],
    ![12, 12, 6, 10, 12, 6, 11, 3, 10, 11, 10, 11, 10, 3],
    ![13, 10, 5, 13, 1, 11, 5, 13, 10, 11, 10, 11, 1, 10]]

/-- Index in `Fin 14` of the product `basisG i * basisG j` in $\mathcal{K}_4$. -/
def basisConcatIdx (i j : Fin 14) : Fin 14 :=
  basisConcatIdxTable i j

/-- $14 \times 14$ table of closed internal loop counts for `basisConcat (basisG i) (basisG j)`. -/
def basisConcatLoopTable : Matrix (Fin 14) (Fin 14) ℕ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1],
    ![0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0],
    ![0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1],
    ![0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0],
    ![0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0],
    ![0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 2, 2, 1, 1],
    ![0, 0, 1, 0, 1, 0, 0, 1, 2, 2, 1, 1, 0, 0],
    ![0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 2, 2, 1, 1],
    ![0, 0, 1, 0, 1, 0, 0, 1, 2, 2, 1, 1, 0, 0],
    ![0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1],
    ![0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0]]

/-- Closure of the 14 basis elements under `basisConcat`:
`basisConcat (basisG i) (basisG j) = basisG (basisConcatIdx i j)`. -/
theorem basisConcat_basisG (i j : Fin 14) :
    basisConcat (basisG i) (basisG j) = basisG (basisConcatIdx i j) := by
  refine Subtype.ext (Equiv.ext fun x ↦ ?_)
  fin_cases i <;> fin_cases j <;> fin_cases x <;> decide

/-- Closed internal loop count of `basisConcat (basisG i) (basisG j)`. -/
theorem basisConcatLoopCount_basisG (i j : Fin 14) :
    basisConcatLoopCount (basisG i) (basisG j) = basisConcatLoopTable i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- A 4-tangle `T` is planar if every smoothed state `s : Fin m → Bool` yields a boundary matching
in the 14-element basis $\{g_1, \dots, g_{14}\}$ of $\mathcal{K}_4$. -/
def IsPlanarTangle {m : ℕ} (T : FourTangle m) : Prop :=
  ∀ s : Fin m → Bool, ∃ i : Fin 14, T.stateBasis s = basisG i

theorem isPlanarTangle_basisTangle (i : Fin 14) : IsPlanarTangle (basisTangle i) := by
  intro s
  have hs : s = default := Subsingleton.elim _ _
  rw [hs]
  refine ⟨i, Subtype.ext (Equiv.ext fun x ↦ ?_)⟩
  fin_cases i <;> fin_cases x <;> decide

theorem isPlanarTangle_fundamentalTangle : IsPlanarTangle fundamentalTangle := by
  let f : (Fin 3 → Bool) → ℤ := fun s ↦
    ∑ i : Fin 14, if fundamentalTangle.stateBasis s = basisG i then 1 else 0
  have hf_le : ∀ s ∈ (Finset.univ : Finset (Fin 3 → Bool)), f s ≤ 1 := by
    intro s _
    by_cases hex : ∃ i₀ : Fin 14, fundamentalTangle.stateBasis s = basisG i₀
    · obtain ⟨i₀, hi₀⟩ := hex
      have heq : f s = 1 := by
        dsimp only [f]
        rw [Finset.sum_eq_single i₀]
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi₀))]
        · intro i _ hne
          rw [ite_eq_right_iff]
          intro h; exact False.elim (hne (basisG_injective (h.symm.trans hi₀)))
        · intro hmem; exact False.elim (hmem (Finset.mem_univ i₀))
      omega
    · have hzero : f s = 0 := by
        dsimp only [f]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [ite_eq_right_iff]
        intro h; exact False.elim (hex ⟨i, h⟩)
      omega
  have hsum_eq : ∑ s ∈ (Finset.univ : Finset (Fin 3 → Bool)), f s =
      ∑ s ∈ (Finset.univ : Finset (Fin 3 → Bool)), (1 : ℤ) := by
    have h1 : ∀ s : Fin 3 → Bool,
        f s = Polynomial.eval 1 (∑ i : Fin 14,
          if fundamentalTangle.stateBasis s = basisG i then
            Polynomial.X ^ fundamentalTangle.stateLoopCount s
          else 0) := by
      intro s
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : fundamentalTangle.stateBasis s = basisG i
      · rw [ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' h)),
          ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' h)),
          Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X, one_pow]
      · rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (h h')),
          ite_eq_right_iff.mpr (fun h' ↦ False.elim (h h')),
          Polynomial.coe_evalRingHom, Polynomial.eval_zero]
    have hcoeff : ∀ i : Fin 14, fundamentalTangle.coeff i =
        (![1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0] : Fin 14 → Polynomial ℤ) i := fun i ↦
      congrFun fundamentalTangle_bracketVec i
    calc
      ∑ s ∈ (Finset.univ : Finset (Fin 3 → Bool)), f s
        = Polynomial.eval 1 (∑ s : Fin 3 → Bool, ∑ i : Fin 14,
            if fundamentalTangle.stateBasis s = basisG i then
              Polynomial.X ^ fundamentalTangle.stateLoopCount s
            else 0) := by
          rw [← Polynomial.coe_evalRingHom, map_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [h1 s, Polynomial.coe_evalRingHom]
      _ = Polynomial.eval 1 (∑ i : Fin 14, fundamentalTangle.coeff i) := by
          rw [Finset.sum_comm]
          refine congrArg (Polynomial.eval 1) (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [FourTangle.coeff_def]
      _ = 8 := by
          simp_rw [hcoeff]
          simp only [Fin.sum_univ_succ, Fin.isValue, Finset.univ_unique, Finset.sum_singleton,
            Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
            Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_zero]
          omega
      _ = ∑ s ∈ (Finset.univ : Finset (Fin 3 → Bool)), (1 : ℤ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
          decide
  have hall : ∀ s ∈ (Finset.univ : Finset (Fin 3 → Bool)), f s = 1 :=
    (Finset.sum_eq_sum_iff_of_le hf_le).mp hsum_eq
  intro s
  by_contra hex
  have hzero : f s = 0 := by
    dsimp only [f]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [ite_eq_right_iff]
    intro h; exact False.elim (hex ⟨i, h⟩)
  have h1 := hall s (Finset.mem_univ s)
  omega

end BasisProduct

section ConcatBilinear

/-- Splitting a state `s : Fin (m + k) → Bool` into the top `m` crossings and bottom `k`
crossings. -/
def splitState {m k : ℕ} (s : Fin (m + k) → Bool) : (Fin m → Bool) × (Fin k → Bool) :=
  (fun i ↦ s (finSumFinEquiv (.inl i)), fun j ↦ s (finSumFinEquiv (.inr j)))

theorem splitState_bijective (m k : ℕ) :
    Function.Bijective (@splitState m k) :=
  ⟨fun s₁ s₂ h ↦ by
      funext idx
      obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective idx
      rcases u with i | j
      · exact congrFun (congrArg Prod.fst h) i
      · exact congrFun (congrArg Prod.snd h) j,
   fun p ↦ ⟨fun idx ↦ Sum.elim p.1 p.2 (finSumFinEquiv.symm idx),
      Prod.ext (funext fun i ↦ by simp [splitState]) (funext fun j ↦ by simp [splitState])⟩⟩

/-- State-by-state boundary matching and loop count of `T.concat T'`. -/
theorem concat_stateBasis_and_loopCount {m k : ℕ} (T : FourTangle m) (T' : FourTangle k)
    (s : Fin (m + k) → Bool) :
    (T.concat T').stateBasis s =
      basisConcat (T.stateBasis (splitState s).1) (T'.stateBasis (splitState s).2) ∧
    (T.concat T').stateLoopCount s =
      T.stateLoopCount (splitState s).1 + T'.stateLoopCount (splitState s).2 +
        basisConcatLoopCount (T.stateBasis (splitState s).1) (T'.stateBasis (splitState s).2) := by
  let s₁ := (splitState s).1
  let s₂ := (splitState s).2
  let halfEquiv : Fin (4 * m) ⊕ Fin (4 * k) ≃ Fin (4 * (m + k)) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let pairSum := congrPM (concatExtEquiv m k).symm (sumPerfectMatching T.edgePair T'.edgePair)
  let I₁ := T.localSmoothingTurn s₁
  let I₂ := T'.localSmoothingTurn s₂
  let I₁₂ := Perm.sumCongr I₁ I₂
  let I_cat := (T.concat T').localSmoothingTurn s
  have hI₁ : ∀ h, I₁ (I₁ h) = h := T.localSmoothingTurn_apply_apply s₁
  have hI₁ne : ∀ h, I₁ h ≠ h := T.localSmoothingTurn_ne s₁
  have hI₂ : ∀ h, I₂ (I₂ h) = h := T'.localSmoothingTurn_apply_apply s₂
  have hI₂ne : ∀ h, I₂ h ≠ h := T'.localSmoothingTurn_ne s₂
  have hI₁₂ : ∀ h, I₁₂ (I₁₂ h) = h := fun h ↦ by rcases h with a | b <;> simp [I₁₂, hI₁, hI₂]
  have hI₁₂ne : ∀ h, I₁₂ h ≠ h := fun h hh ↦ by
    rcases h with a | b
    · exact hI₁ne a (Sum.inl.inj hh)
    · exact hI₂ne b (Sum.inr.inj hh)
  have hI_conj : I_cat = halfEquiv.permCongr I₁₂ := by
    refine Equiv.Perm.ext fun x ↦ ?_
    obtain ⟨u, rfl⟩ := halfEquiv.surjective x
    rcases u with a | b
    · obtain ⟨a', rfl⟩ := T.halfEdge.surjective a
      obtain ⟨⟨i, sl⟩, rfl⟩ := (crossingSlotEquiv m).surjective a'
      have hhe : ∀ sl' : Fin 4,
          (T.concat T').halfEdge (halfEquiv (.inl (crossingSlotEquiv m (i, sl')))) =
            halfEquiv (.inl (T.halfEdge (crossingSlotEquiv m (i, sl')))) := by
        intro sl'
        rw [FourTangle.concat_halfEdge]; simp [halfEquiv, Equiv.permCongr_apply]
      have hhe_symm : (T.concat T').halfEdge.symm
          (halfEquiv (.inl (T.halfEdge (crossingSlotEquiv m (i, sl))))) =
          halfEquiv (.inl (crossingSlotEquiv m (i, sl))) :=
        (T.concat T').halfEdge.symm_apply_eq.mpr (hhe sl).symm
      have hidx' : ∀ sl' : Fin 4,
          (crossingSlotEquiv (m + k)).symm (halfEquiv (.inl (crossingSlotEquiv m (i, sl')))) =
            (finSumFinEquiv (.inl i), sl') := by
        intro sl'
        apply (crossingSlotEquiv (m + k)).injective
        rw [Equiv.apply_symm_apply]
        ext
        simp [halfEquiv, crossingSlotEquiv_apply_val, finSumFinEquiv_apply_left]
      have hidx_fwd : crossingSlotEquiv (m + k)
          (finSumFinEquiv (.inl i), slotSmoothing (s (finSumFinEquiv (.inl i))) sl) =
          halfEquiv (.inl (crossingSlotEquiv m
            (i, slotSmoothing (s (finSumFinEquiv (.inl i))) sl))) :=
        ((crossingSlotEquiv (m + k)).symm_apply_eq.mp (hidx' _)).symm
      calc
        I_cat (halfEquiv (.inl (T.halfEdge (crossingSlotEquiv m (i, sl)))))
          = (T.concat T').halfEdge ((crossingSlotEquiv (m + k)).permCongr
              (Equiv.prodCongrRight fun idx ↦ slotSmoothing (s idx))
              ((T.concat T').halfEdge.symm
                (halfEquiv (.inl (T.halfEdge (crossingSlotEquiv m (i, sl))))))) := by
            dsimp only [I_cat]; rw [FourTangle.localSmoothingTurn_def, Equiv.permCongr_apply]
        _ = halfEquiv (.inl (T.halfEdge (crossingSlotEquiv m
              (i, slotSmoothing (s (finSumFinEquiv (.inl i))) sl)))) := by
            rw [hhe_symm, Equiv.permCongr_apply, hidx' sl, Equiv.prodCongrRight_apply,
              hidx_fwd, hhe]
        _ = (halfEquiv.permCongr I₁₂)
              (halfEquiv (.inl (T.halfEdge (crossingSlotEquiv m (i, sl))))) := by
            dsimp only [I₁₂, I₁, s₁, splitState]
            rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply, Sum.map_inl,
              FourTangle.localSmoothingTurn_def, Equiv.permCongr_apply, Equiv.permCongr_apply,
              Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.prodCongrRight_apply]
    · obtain ⟨b', rfl⟩ := T'.halfEdge.surjective b
      obtain ⟨⟨j, sl⟩, rfl⟩ := (crossingSlotEquiv k).surjective b'
      have hhe : ∀ sl' : Fin 4,
          (T.concat T').halfEdge (halfEquiv (.inr (crossingSlotEquiv k (j, sl')))) =
            halfEquiv (.inr (T'.halfEdge (crossingSlotEquiv k (j, sl')))) := by
        intro sl'
        rw [FourTangle.concat_halfEdge]; simp [halfEquiv, Equiv.permCongr_apply]
      have hhe_symm : (T.concat T').halfEdge.symm
          (halfEquiv (.inr (T'.halfEdge (crossingSlotEquiv k (j, sl))))) =
          halfEquiv (.inr (crossingSlotEquiv k (j, sl))) :=
        (T.concat T').halfEdge.symm_apply_eq.mpr (hhe sl).symm
      have hidx' : ∀ sl' : Fin 4,
          (crossingSlotEquiv (m + k)).symm (halfEquiv (.inr (crossingSlotEquiv k (j, sl')))) =
            (finSumFinEquiv (.inr j), sl') := by
        intro sl'
        apply (crossingSlotEquiv (m + k)).injective
        rw [Equiv.apply_symm_apply]
        ext
        simp [halfEquiv, crossingSlotEquiv_apply_val, finSumFinEquiv_apply_right]
        omega
      have hidx_fwd : crossingSlotEquiv (m + k)
          (finSumFinEquiv (.inr j), slotSmoothing (s (finSumFinEquiv (.inr j))) sl) =
          halfEquiv (.inr (crossingSlotEquiv k
            (j, slotSmoothing (s (finSumFinEquiv (.inr j))) sl))) :=
        ((crossingSlotEquiv (m + k)).symm_apply_eq.mp (hidx' _)).symm
      calc
        I_cat (halfEquiv (.inr (T'.halfEdge (crossingSlotEquiv k (j, sl)))))
          = (T.concat T').halfEdge ((crossingSlotEquiv (m + k)).permCongr
              (Equiv.prodCongrRight fun idx ↦ slotSmoothing (s idx))
              ((T.concat T').halfEdge.symm
                (halfEquiv (.inr (T'.halfEdge (crossingSlotEquiv k (j, sl))))))) := by
            dsimp only [I_cat]; rw [FourTangle.localSmoothingTurn_def, Equiv.permCongr_apply]
        _ = halfEquiv (.inr (T'.halfEdge (crossingSlotEquiv k
              (j, slotSmoothing (s (finSumFinEquiv (.inr j))) sl)))) := by
            rw [hhe_symm, Equiv.permCongr_apply, hidx' sl, Equiv.prodCongrRight_apply,
              hidx_fwd, hhe]
        _ = (halfEquiv.permCongr I₁₂)
              (halfEquiv (.inr (T'.halfEdge (crossingSlotEquiv k (j, sl))))) := by
            dsimp only [I₁₂, I₂, s₂, splitState]
            rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply, Sum.map_inr,
              FourTangle.localSmoothingTurn_def, Equiv.permCongr_apply, Equiv.permCongr_apply,
              Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.prodCongrRight_apply]
  have hI_cat : ∀ h, I_cat (I_cat h) = h := (T.concat T').localSmoothingTurn_apply_apply s
  have hI_cat_ne : ∀ h, I_cat h ≠ h := (T.concat T').localSmoothingTurn_ne s
  let β := Fin (4 * m) ⊕ Fin (4 * k)
  let γ := Fin 4 ⊕ Fin 4
  let ψ : (Fin 8 ⊕ β) ⊕ γ ≃ (β ⊕ Fin 8) ⊕ γ :=
    Equiv.sumCongr (Equiv.sumComm (Fin 8) β) (Equiv.refl γ)
  let E_left : PerfectMatching ((Fin 8 ⊕ β) ⊕ γ) := congrPM ψ.symm pairSum
  have hcat_edge : congrPM (Equiv.sumComm (Fin (4 * (m + k))) (Fin 8)) (T.concat T').edgePair =
      congrPM (Equiv.sumCongr (Equiv.refl (Fin 8)) halfEquiv)
        (glueMatching E_left interfaceInvolution
          interfaceInvolution_apply_apply interfaceInvolution_ne) := by
    have h1 : congrPM (Equiv.sumComm (Fin (4 * (m + k))) (Fin 8)) (T.concat T').edgePair =
        congrPM (Equiv.sumCongr (Equiv.refl (Fin 8)) halfEquiv)
          (congrPM (Equiv.sumComm β (Fin 8))
            (glueMatching pairSum interfaceInvolution
              interfaceInvolution_apply_apply interfaceInvolution_ne)) := by
      refine Subtype.ext (Equiv.ext fun x ↦ ?_)
      simp only [congrPM_val_apply, FourTangle.concat_edgePair, Equiv.sumCongr_symm,
        Equiv.sumCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
        Equiv.sumComm_symm, Equiv.sumComm_apply]
      rcases x with b | h
      · simp only [Sum.swap_inl, Sum.map_inr, id_eq]
        change (Sum.map halfEquiv id ((glueMatching pairSum interfaceInvolution
            interfaceInvolution_apply_apply interfaceInvolution_ne).val (.inr b))).swap =
          Sum.map id halfEquiv ((glueMatching pairSum interfaceInvolution
            interfaceInvolution_apply_apply interfaceInvolution_ne).val (.inr b)).swap
        cases hres : (glueMatching pairSum interfaceInvolution
          interfaceInvolution_apply_apply interfaceInvolution_ne).val (.inr b) <;>
          simp only [Sum.swap_inl, Sum.swap_inr, Sum.map_inl, Sum.map_inr, id_eq]
      · obtain ⟨u, rfl⟩ := halfEquiv.surjective h
        simp only [Sum.swap_inr, Sum.map_inl, Sum.map_inr]
        rw [show (finSumFinEquiv.trans (finCongr _)) = halfEquiv from rfl,
          Equiv.symm_apply_apply]
        change (Sum.map halfEquiv id ((glueMatching pairSum interfaceInvolution
            interfaceInvolution_apply_apply interfaceInvolution_ne).val (.inl u))).swap =
          Sum.map id halfEquiv ((glueMatching pairSum interfaceInvolution
            interfaceInvolution_apply_apply interfaceInvolution_ne).val (.inl u)).swap
        cases hres : (glueMatching pairSum interfaceInvolution
          interfaceInvolution_apply_apply interfaceInvolution_ne).val (.inl u) <;>
          simp only [Sum.swap_inl, Sum.swap_inr, Sum.map_inl, Sum.map_inr, id_eq]
    rw [h1]
    congr 1
    have h2 := glueMatching_congr_sum (Equiv.sumComm β (Fin 8)) (Equiv.refl γ)
      pairSum interfaceInvolution interfaceInvolution_apply_apply interfaceInvolution_ne
      interfaceInvolution_apply_apply interfaceInvolution_ne
    exact h2.symm
  have hbasis_step1 : (T.concat T').stateBasis s =
      glueMatching (glueMatching E_left interfaceInvolution
          interfaceInvolution_apply_apply interfaceInvolution_ne)
        I₁₂ hI₁₂ hI₁₂ne := by
    rw [FourTangle.stateBasis_def, hcat_edge]
    have hstep_cat :
        glueMatching
          (congrPM (Equiv.sumCongr (Equiv.refl (Fin 8)) halfEquiv)
            (glueMatching E_left interfaceInvolution
              interfaceInvolution_apply_apply interfaceInvolution_ne))
          ((T.concat T').localSmoothingTurn s)
          ((T.concat T').localSmoothingTurn_apply_apply s)
          ((T.concat T').localSmoothingTurn_ne s) =
        glueMatching
          (congrPM (Equiv.sumCongr (Equiv.refl (Fin 8)) halfEquiv)
            (glueMatching E_left interfaceInvolution
              interfaceInvolution_apply_apply interfaceInvolution_ne))
          (halfEquiv.permCongr I₁₂)
          (fun h ↦ by simp [hI₁₂])
          (fun h hh ↦ hI₁₂ne (halfEquiv.symm h) (halfEquiv.injective (by simpa using hh))) := by
      refine Subtype.ext (Equiv.ext fun x ↦ ?_)
      change (glueMatching _ I_cat _ _).val x = _
      simp only [hI_conj]
    rw [hstep_cat]
    have hc := glueMatching_congr_sum (Equiv.refl (Fin 8)) halfEquiv
      (glueMatching E_left interfaceInvolution
        interfaceInvolution_apply_apply interfaceInvolution_ne)
      I₁₂ hI₁₂ hI₁₂ne
      (fun h ↦ by simp [hI₁₂])
      (fun h hh ↦ hI₁₂ne (halfEquiv.symm h) (halfEquiv.injective (by simpa using hh)))
    exact hc
  let φ : ((Fin 8 ⊕ γ) ⊕ β) ≃ (Fin 8 ⊕ β) ⊕ γ :=
    (Equiv.sumAssoc (Fin 8) γ β).trans
      ((Equiv.sumCongr (Equiv.refl (Fin 8)) (Equiv.sumComm γ β)).trans
        (Equiv.sumAssoc (Fin 8) β γ).symm)
  let E_right : PerfectMatching ((Fin 8 ⊕ γ) ⊕ β) := congrPM φ.symm E_left
  have hswap_assoc :
      glueMatching (glueMatching E_left interfaceInvolution
          interfaceInvolution_apply_apply interfaceInvolution_ne)
        I₁₂ hI₁₂ hI₁₂ne =
      glueMatching (glueMatching E_right I₁₂ hI₁₂ hI₁₂ne)
        interfaceInvolution interfaceInvolution_apply_apply interfaceInvolution_ne := by
    have hA1 := glueMatching_sumAssoc E_left I₁₂ interfaceInvolution hI₁₂ hI₁₂ne
      interfaceInvolution_apply_apply interfaceInvolution_ne
      (fun x ↦ by
        rcases x with a | b
        · exact congrArg Sum.inl (hI₁₂ a)
        · exact congrArg Sum.inr (interfaceInvolution_apply_apply b))
      (fun x hx ↦ by
        rcases x with a | b
        · exact hI₁₂ne a (Sum.inl.inj hx)
        · exact interfaceInvolution_ne b (Sum.inr.inj hx))
    have hA2 := glueMatching_sumAssoc E_right interfaceInvolution I₁₂
      interfaceInvolution_apply_apply interfaceInvolution_ne hI₁₂ hI₁₂ne
      (fun x ↦ by
        rcases x with a | b
        · exact congrArg Sum.inl (interfaceInvolution_apply_apply a)
        · exact congrArg Sum.inr (hI₁₂ b))
      (fun x hx ↦ by
        rcases x with a | b
        · exact interfaceInvolution_ne a (Sum.inl.inj hx)
        · exact hI₁₂ne b (Sum.inr.inj hx))
    rw [hA1, hA2]
    have hc := glueMatching_congr_sum (Equiv.refl (Fin 8)) (Equiv.sumComm γ β)
      (congrPM (Equiv.sumAssoc (Fin 8) γ β) E_right) (Perm.sumCongr interfaceInvolution I₁₂)
      (fun x ↦ by
        rcases x with a | b
        · exact congrArg Sum.inl (interfaceInvolution_apply_apply a)
        · exact congrArg Sum.inr (hI₁₂ b))
      (fun x hx ↦ by
        rcases x with a | b
        · exact interfaceInvolution_ne a (Sum.inl.inj hx)
        · exact hI₁₂ne b (Sum.inr.inj hx))
      (fun x ↦ by
        rcases x with a | b
        · exact congrArg Sum.inl (hI₁₂ a)
        · exact congrArg Sum.inr (interfaceInvolution_apply_apply b))
      (fun x hx ↦ by
        rcases x with a | b
        · exact hI₁₂ne a (Sum.inl.inj hx)
        · exact interfaceInvolution_ne b (Sum.inr.inj hx))
    have heqE : congrPM (Equiv.sumCongr (Equiv.refl (Fin 8)) (Equiv.sumComm γ β))
        (congrPM (Equiv.sumAssoc (Fin 8) γ β) E_right) =
        congrPM (Equiv.sumAssoc (Fin 8) β γ) E_left := by
      refine Subtype.ext (Equiv.ext fun z ↦ ?_)
      simp [E_right, φ]
    have heqI : (Equiv.sumComm γ β).permCongr (Perm.sumCongr interfaceInvolution I₁₂) =
        Perm.sumCongr I₁₂ interfaceInvolution := by
      ext x; rcases x with a | b <;> rfl
    simp only [heqE, heqI] at hc
    exact hc
  let σ : ((Fin 8 ⊕ Fin 8) ⊕ (Fin (4 * m) ⊕ Fin (4 * k))) ≃
      ((Fin 8 ⊕ γ) ⊕ β) :=
    Equiv.sumCongr basisConcatEquiv.symm (Equiv.refl β)
  let e_left : (Fin (4 * m) ⊕ Fin 8) ⊕ (Fin (4 * k) ⊕ Fin 8) ≃ (Fin 8 ⊕ γ) ⊕ β :=
    (concatExtEquiv m k).symm.trans (ψ.symm.trans φ.symm)
  let e_right : (Fin (4 * m) ⊕ Fin 8) ⊕ (Fin (4 * k) ⊕ Fin 8) ≃ (Fin 8 ⊕ γ) ⊕ β :=
    ((Equiv.sumCongr (Equiv.sumComm (Fin (4 * m)) (Fin 8))
      (Equiv.sumComm (Fin (4 * k)) (Fin 8))).trans
      (Equiv.sumSumSumComm (Fin 8) (Fin (4 * m)) (Fin 8) (Fin (4 * k)))).trans σ
  have he_eq : e_left = e_right := by
    ext z
    rcases z with (h | b) | (h | b)
    · rfl
    · by_cases hb : b.val < 4 <;> simp [e_left, e_right, σ, φ, ψ, basisConcatEquiv, hb]
    · rfl
    · by_cases hb : b.val < 4 <;> simp [e_left, e_right, σ, φ, ψ, basisConcatEquiv, hb]
  have hE_right_eq : E_right =
      congrPM σ
        (congrPM (Equiv.sumSumSumComm (Fin 8) (Fin (4 * m)) (Fin 8) (Fin (4 * k)))
          (sumPerfectMatching
            (congrPM (Equiv.sumComm (Fin (4 * m)) (Fin 8)) T.edgePair)
            (congrPM (Equiv.sumComm (Fin (4 * k)) (Fin 8)) T'.edgePair))) := by
    have hL : E_right = congrPM e_left (sumPerfectMatching T.edgePair T'.edgePair) := by
      refine Subtype.ext (Equiv.ext fun x ↦ ?_)
      simp [E_right, E_left, pairSum, e_left, congrPM_val_apply]
    have hR :
        congrPM σ
          (congrPM (Equiv.sumSumSumComm (Fin 8) (Fin (4 * m)) (Fin 8) (Fin (4 * k)))
            (sumPerfectMatching
              (congrPM (Equiv.sumComm (Fin (4 * m)) (Fin 8)) T.edgePair)
              (congrPM (Equiv.sumComm (Fin (4 * k)) (Fin 8)) T'.edgePair))) =
        congrPM e_right (sumPerfectMatching T.edgePair T'.edgePair) := by
      refine Subtype.ext (Equiv.ext fun x ↦ ?_)
      simp only [congrPM_val_apply, e_right, Equiv.trans_apply, Equiv.symm_trans_apply,
        Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.sumComm_symm, Equiv.sumComm_apply]
      rcases ((Equiv.sumSumSumComm (Fin 8) (Fin (4 * m)) (Fin 8) (Fin (4 * k))).symm (σ.symm x))
        with (b | h) | (b | h) <;>
        simp [sumPerfectMatching_val_inl, sumPerfectMatching_val_inr]
    rw [hL, hR, he_eq]
  have hglue_right : glueMatching E_right I₁₂ hI₁₂ hI₁₂ne =
      congrPM basisConcatEquiv.symm
        (sumPerfectMatching (T.stateBasis s₁) (T'.stateBasis s₂)) := by
    rw [hE_right_eq]
    have hc := glueMatching_congr_sum basisConcatEquiv.symm (Equiv.refl β)
      (congrPM (Equiv.sumSumSumComm (Fin 8) (Fin (4 * m)) (Fin 8) (Fin (4 * k)))
        (sumPerfectMatching
          (congrPM (Equiv.sumComm (Fin (4 * m)) (Fin 8)) T.edgePair)
          (congrPM (Equiv.sumComm (Fin (4 * k)) (Fin 8)) T'.edgePair)))
      I₁₂ hI₁₂ hI₁₂ne hI₁₂ hI₁₂ne
    have hsp := glueMatching_sumPerfectMatching
      (congrPM (Equiv.sumComm (Fin (4 * m)) (Fin 8)) T.edgePair) I₁ hI₁ hI₁ne
      (congrPM (Equiv.sumComm (Fin (4 * k)) (Fin 8)) T'.edgePair) I₂ hI₂ hI₂ne
      hI₁₂ hI₁₂ne
    rw [FourTangle.stateBasis_def, FourTangle.stateBasis_def]
    exact hc.trans (congrArg (congrPM basisConcatEquiv.symm) hsp)
  refine ⟨?_, ?_⟩
  · rw [hbasis_step1, hswap_assoc, hglue_right]; rfl
  · let rankγ : γ → ℕ := Sum.elim (fun j : Fin 4 ↦ j.val) (fun j : Fin 4 ↦ j.val + 4)
    have hrankγ : Function.Injective rankγ := by
      intro x y h
      rcases x with a | a <;> rcases y with b | b <;>
        have ha := a.isLt <;> have hb := b.isLt <;>
        simp only [rankγ, Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg Sum.inl (Fin.ext (by omega))
      · omega
      · omega
      · exact congrArg Sum.inr (Fin.ext (by omega))
    let rankβ : β → ℕ :=
      Sum.elim (fun a : Fin (4 * m) ↦ a.val) (fun b : Fin (4 * k) ↦ b.val + 4 * m)
    have hrankβ : Function.Injective rankβ := by
      intro x y h
      rcases x with a | a <;> rcases y with b | b <;>
        have ha := a.isLt <;> have hb := b.isLt <;>
        simp only [rankβ, Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg Sum.inl (Fin.ext (by omega))
      · omega
      · omega
      · exact congrArg Sum.inr (Fin.ext (by omega))
    let rankβγ : β ⊕ γ → ℕ := Sum.elim (fun b ↦ rankβ b + 8) rankγ
    have hrankβγ : Function.Injective rankβγ := by
      intro x y h
      rcases x with b₁ | c₁ <;> rcases y with b₂ | c₂ <;>
        simp only [rankβγ, Sum.elim_inl, Sum.elim_inr,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h ⊢
      · exact hrankβ (by omega)
      · rcases c₂ with j | j <;> have := j.isLt <;> simp [rankγ] at h <;> omega
      · rcases c₁ with j | j <;> have := j.isLt <;> simp [rankγ] at h <;> omega
      · exact hrankγ h
    let rankγβ : γ ⊕ β → ℕ := Sum.elim rankγ (fun b ↦ rankβ b + 8)
    have hrankγβ : Function.Injective rankγβ := by
      intro x y h
      rcases x with c₁ | b₁ <;> rcases y with c₂ | b₂ <;>
        simp only [rankγβ, Sum.elim_inl, Sum.elim_inr,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h ⊢
      · exact hrankγ h
      · rcases c₁ with j | j <;> have := j.isLt <;> simp [rankγ] at h <;> omega
      · rcases c₂ with j | j <;> have := j.isLt <;> simp [rankγ] at h <;> omega
      · exact hrankβ (by omega)
    have hloop_cat : glueLoopCount Fin.val
        (congrPM (Equiv.sumComm (Fin (4 * (m + k))) (Fin 8)) (T.concat T').edgePair) I_cat =
        glueLoopCount rankβ
          (glueMatching E_left interfaceInvolution
            interfaceInvolution_apply_apply interfaceInvolution_ne)
          I₁₂ := by
      rw [hcat_edge]
      rw [hI_conj]
      have hc := glueLoopCount_congr_sum (Equiv.refl (Fin 8)) halfEquiv
        rankβ hrankβ Fin.val Fin.val_injective
        (glueMatching E_left interfaceInvolution
          interfaceInvolution_apply_apply interfaceInvolution_ne)
        I₁₂ hI₁₂ hI₁₂ne
      exact hc
    have hloop_left : glueLoopCount rankγ pairSum interfaceInvolution =
        glueLoopCount rankγ E_left interfaceInvolution := by
      have hc := glueLoopCount_congr_sum (Equiv.sumComm β (Fin 8)) (Equiv.refl γ)
        rankγ hrankγ rankγ hrankγ pairSum interfaceInvolution
        interfaceInvolution_apply_apply interfaceInvolution_ne
      exact hc.symm
    have hloop_assoc1 := glueLoopCount_sumAssoc rankβ hrankβ rankγ hrankγ rankβγ hrankβγ
      E_left I₁₂ interfaceInvolution hI₁₂ hI₁₂ne
      interfaceInvolution_apply_apply interfaceInvolution_ne
    have hloop_assoc2 := glueLoopCount_sumAssoc rankγ hrankγ rankβ hrankβ rankγβ hrankγβ
      E_right interfaceInvolution I₁₂
      interfaceInvolution_apply_apply interfaceInvolution_ne hI₁₂ hI₁₂ne
    have hloop_mid : glueLoopCount rankβγ (congrPM (Equiv.sumAssoc (Fin 8) β γ) E_left)
        (Perm.sumCongr I₁₂ interfaceInvolution) =
        glueLoopCount rankγβ (congrPM (Equiv.sumAssoc (Fin 8) γ β) E_right)
          (Perm.sumCongr interfaceInvolution I₁₂) := by
      have hc := glueLoopCount_congr_sum (Equiv.refl (Fin 8)) (Equiv.sumComm γ β)
        rankγβ hrankγβ rankβγ hrankβγ
        (congrPM (Equiv.sumAssoc (Fin 8) γ β) E_right) (Perm.sumCongr interfaceInvolution I₁₂)
        (fun x ↦ by
          rcases x with a | b
          · exact congrArg Sum.inl (interfaceInvolution_apply_apply a)
          · exact congrArg Sum.inr (hI₁₂ b))
        (fun x hx ↦ by
          rcases x with a | b
          · exact interfaceInvolution_ne a (Sum.inl.inj hx)
          · exact hI₁₂ne b (Sum.inr.inj hx))
      have heqE : congrPM (Equiv.sumCongr (Equiv.refl (Fin 8)) (Equiv.sumComm γ β))
          (congrPM (Equiv.sumAssoc (Fin 8) γ β) E_right) =
          congrPM (Equiv.sumAssoc (Fin 8) β γ) E_left := by
        refine Subtype.ext (Equiv.ext fun z ↦ ?_)
        simp [E_right, φ]
      have heqI : (Equiv.sumComm γ β).permCongr (Perm.sumCongr interfaceInvolution I₁₂) =
          Perm.sumCongr I₁₂ interfaceInvolution := by
        ext x; rcases x with a | b <;> rfl
      rw [heqI, heqE] at hc
      exact hc
    have hloop_right1 : glueLoopCount rankβ E_right I₁₂ =
        T.stateLoopCount s₁ - T.crossinglessComponentCount +
          (T'.stateLoopCount s₂ - T'.crossinglessComponentCount) := by
      rw [hE_right_eq]
      have hc := glueLoopCount_congr_sum basisConcatEquiv.symm (Equiv.refl β)
        rankβ hrankβ rankβ hrankβ
        (congrPM (Equiv.sumSumSumComm (Fin 8) (Fin (4 * m)) (Fin 8) (Fin (4 * k)))
          (sumPerfectMatching
            (congrPM (Equiv.sumComm (Fin (4 * m)) (Fin 8)) T.edgePair)
            (congrPM (Equiv.sumComm (Fin (4 * k)) (Fin 8)) T'.edgePair)))
        I₁₂ hI₁₂ hI₁₂ne
      have hI12_refl : (Equiv.refl β).permCongr I₁₂ = I₁₂ := by ext x; rfl
      rw [hI12_refl] at hc
      have hsp := glueLoopCount_sumPerfectMatching
        Fin.val Fin.val_injective Fin.val Fin.val_injective
        rankβ hrankβ
        (congrPM (Equiv.sumComm (Fin (4 * m)) (Fin 8)) T.edgePair) I₁ hI₁ hI₁ne
        (congrPM (Equiv.sumComm (Fin (4 * k)) (Fin 8)) T'.edgePair) I₂ hI₂ hI₂ne
      rw [hc, hsp, FourTangle.stateLoopCount_def, FourTangle.stateLoopCount_def]
      simp [I₁, I₂, s₁, s₂]
    have hloop_right2 :
        glueLoopCount rankγ (glueMatching E_right I₁₂ hI₁₂ hI₁₂ne) interfaceInvolution =
        basisConcatLoopCount (T.stateBasis s₁) (T'.stateBasis s₂) := by
      rw [hglue_right]; rfl
    rw [FourTangle.stateLoopCount_def, FourTangle.concat_crossinglessComponentCount, hloop_cat]
    change T.crossinglessComponentCount + T'.crossinglessComponentCount +
        glueLoopCount rankγ pairSum interfaceInvolution +
      glueLoopCount rankβ
        (glueMatching E_left interfaceInvolution
          interfaceInvolution_apply_apply interfaceInvolution_ne) I₁₂ =
      T.stateLoopCount s₁ + T'.stateLoopCount s₂ +
        basisConcatLoopCount (T.stateBasis s₁) (T'.stateBasis s₂)
    rw [hloop_left]
    simp only [add_assoc]
    rw [hloop_assoc1, hloop_mid, ← hloop_assoc2, hloop_right1, hloop_right2]
    rw [FourTangle.stateLoopCount_def, FourTangle.stateLoopCount_def]
    omega

theorem isPlanarTangle_concat {m k : ℕ} {T : FourTangle m} {T' : FourTangle k}
    (hT : IsPlanarTangle T) (hT' : IsPlanarTangle T') :
    IsPlanarTangle (T.concat T') := by
  intro s
  obtain ⟨i, hi⟩ := hT (splitState s).1
  obtain ⟨j, hj⟩ := hT' (splitState s).2
  refine ⟨basisConcatIdx i j, ?_⟩
  rw [(concat_stateBasis_and_loopCount T T' s).1, hi, hj, basisConcat_basisG]

theorem isPlanarTangle_fundamentalTangle_iterConcat (n : ℕ) :
    IsPlanarTangle (fundamentalTangle.iterConcat n) := by
  induction n with
  | zero =>
    rw [FourTangle.iterConcat_zero]
    intro s
    have hsub : Subsingleton (Fin (0 * 3) → Bool) :=
      ⟨fun a b ↦ funext fun i ↦ False.elim (by have := i.isLt; simp at this)⟩
    have hs : s = default := hsub.elim _ _
    rw [hs]
    refine ⟨0, Subtype.ext (Equiv.ext fun x ↦ ?_)⟩
    fin_cases x <;> decide
  | succ n ih =>
    rw [FourTangle.iterConcat_succ]
    intro s
    have hcast : ∀ {a b : ℕ} (hab : a = b) (U : FourTangle a),
        IsPlanarTangle U → IsPlanarTangle (hab ▸ U) := by
      rintro a b rfl U hU; exact hU
    exact hcast (Nat.succ_mul n 3).symm _
      (isPlanarTangle_concat ih isPlanarTangle_fundamentalTangle) s

/-- Bilinear expansion of `(T.concat T').coeff r` for planar 4-tangles `T` and `T'`. -/
theorem FourTangle.coeff_concat {m k : ℕ} {T : FourTangle m} {T' : FourTangle k}
    (hT : IsPlanarTangle T) (hT' : IsPlanarTangle T') (r : Fin 14) :
    (T.concat T').coeff r =
      ∑ i : Fin 14, ∑ j : Fin 14,
        T.coeff i * T'.coeff j *
          (if basisConcat (basisG i) (basisG j) = basisG r then
            Polynomial.X ^ basisConcatLoopCount (basisG i) (basisG j)
          else 0) := by
  rw [FourTangle.coeff_def]
  refine (Fintype.sum_bijective (@splitState m k) (splitState_bijective m k)
    (fun s ↦ if (T.concat T').stateBasis s = basisG r then
      Polynomial.X ^ (T.concat T').stateLoopCount s else 0)
    (fun p : (Fin m → Bool) × (Fin k → Bool) ↦
      if basisConcat (T.stateBasis p.1) (T'.stateBasis p.2) = basisG r then
        Polynomial.X ^ (T.stateLoopCount p.1 + T'.stateLoopCount p.2 +
          basisConcatLoopCount (T.stateBasis p.1) (T'.stateBasis p.2))
      else 0)
    (fun s ↦ by
      rcases concat_stateBasis_and_loopCount T T' s with ⟨hb, hl⟩
      rw [hb, hl])).trans ?_
  rw [Fintype.sum_prod_type]
  have hpart₁ : ∀ f : (Fin m → Bool) → Polynomial ℤ,
      ∑ s₁ : Fin m → Bool, f s₁ =
        ∑ i : Fin 14, ∑ s₁ : Fin m → Bool, if T.stateBasis s₁ = basisG i then f s₁ else 0 := by
    intro f
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    obtain ⟨i₀, hi₀⟩ := hT s₁
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀]
    · intro i _ hne
      rw [ite_eq_right_iff]
      intro h; exact False.elim (hne (basisG_injective (h.symm.trans hi₀)))
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i₀))
  have hpart₂ : ∀ f : (Fin k → Bool) → Polynomial ℤ,
      ∑ s₂ : Fin k → Bool, f s₂ =
        ∑ j : Fin 14, ∑ s₂ : Fin k → Bool, if T'.stateBasis s₂ = basisG j then f s₂ else 0 := by
    intro f
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    obtain ⟨j₀, hj₀⟩ := hT' s₂
    rw [Finset.sum_eq_single j₀]
    · simp [hj₀]
    · intro j _ hne
      rw [ite_eq_right_iff]
      intro h; exact False.elim (hne (basisG_injective (h.symm.trans hj₀)))
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
  let body : (Fin m → Bool) → Polynomial ℤ := fun s₁ ↦ ∑ s₂ : Fin k → Bool,
    if basisConcat (T.stateBasis s₁) (T'.stateBasis s₂) = basisG r then
      Polynomial.X ^ (T.stateLoopCount s₁ + T'.stateLoopCount s₂ +
        basisConcatLoopCount (T.stateBasis s₁) (T'.stateBasis s₂))
    else 0
  refine (hpart₁ body).trans ?_
  dsimp only [body]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [FourTangle.coeff_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  split_ifs with hi
  · simp only [hi]
    let body₂ : (Fin k → Bool) → Polynomial ℤ := fun s₂ ↦
      if basisConcat (basisG i) (T'.stateBasis s₂) = basisG r then
        Polynomial.X ^ (T.stateLoopCount s₁ + T'.stateLoopCount s₂ +
          basisConcatLoopCount (basisG i) (T'.stateBasis s₂))
      else 0
    refine (hpart₂ body₂).trans ?_
    dsimp only [body₂]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    by_cases hj : T'.stateBasis s₂ = basisG j <;>
      simp [hj, pow_add, mul_comm]
  · simp

end ConcatBilinear

section Table2AndLemmas42_43

private theorem vecCons14_apply {α : Type*}
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : α) :
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α)
      ⟨0, by omega⟩ = a0 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α)
      ⟨1, by omega⟩ = a1 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α)
      ⟨2, by omega⟩ = a2 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α)
      ⟨3, by omega⟩ = a3 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α)
      ⟨4, by omega⟩ = a4 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α)
      ⟨5, by omega⟩ = a5 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α)
      ⟨6, by omega⟩ = a6 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α)
      ⟨7, by omega⟩ = a7 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α)
      ⟨8, by omega⟩ = a8 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α)
      ⟨9, by omega⟩ = a9 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α)
      ⟨10, by omega⟩ = a10 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α)
      ⟨11, by omega⟩ = a11 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α)
      ⟨12, by omega⟩ = a12 ∧
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → α)
      ⟨13, by omega⟩ = a13 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def stepEntryCoeff (c : ℕ) (i r : Fin 14) : ℤ :=
  ∑ j : Fin 14,
    (![1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0] : Fin 14 → ℤ) j *
      if basisConcatIdxTable i j = r ∧ basisConcatLoopTable i j = c then 1 else 0

private theorem coeff_two_poly (c : ℕ) :
    ((2 : Polynomial ℤ)).coeff c = if c = 0 then 2 else 0 := by
  rcases c with _ | c <;> simp

private theorem coeff_three_poly (c : ℕ) :
    ((3 : Polynomial ℤ)).coeff c = if c = 0 then 3 else 0 := by
  rcases c with _ | c <;> simp

private theorem stepEntryCoeff_eq_statesMatrix14 (c : ℕ) (hc : c ≤ 2) (i r : Fin 14) :
    stepEntryCoeff c i r = ((statesMatrix14 Polynomial.X) r i).coeff c := by
  have hc012 : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases hc012 with rfl | rfl | rfl <;>
    (fin_cases r <;> fin_cases i <;>
      simp only [statesMatrix14_def, vecCons14_apply,
        Polynomial.coeff_add, Polynomial.coeff_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one,
        coeff_two_poly, coeff_three_poly,
        Polynomial.coeff_ofNat_zero, Nat.reduceEqDiff, ↓reduceIte] <;>
      decide)

/-- Lemma 4.3 (`\label{eq:matrixdefinition}`, matrix step $A_{n+1} = M A_n$) and Lemma 4.2 for
`G_n = fundamentalTangle.iterConcat n`, derived from Table 2. -/
theorem fundamentalTangle_iterConcat_bracketVec_succ (n : ℕ) :
    (fundamentalTangle.iterConcat (n + 1)).bracketVec =
      (statesMatrix14 Polynomial.X).mulVec (fundamentalTangle.iterConcat n).bracketVec := by
  have hcast : ∀ {a b : ℕ} (hab : a = b) (U : FourTangle a) (r : Fin 14),
      (hab ▸ U).coeff r = U.coeff r := by
    rintro a b rfl U r; rfl
  have hloop_le : ∀ a b : Fin 14, basisConcatLoopTable a b ≤ 2 := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  have hentry : ∀ (i r : Fin 14),
      (∑ j : Fin 14,
        (![1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0] : Fin 14 → Polynomial ℤ) j *
          (if basisConcat (basisG i) (basisG j) = basisG r then
            Polynomial.X ^ basisConcatLoopCount (basisG i) (basisG j)
          else 0)) =
      (statesMatrix14 Polynomial.X) r i := by
    intro i r
    simp only [basisConcat_basisG, basisConcatLoopCount_basisG, basisG_injective.eq_iff]
    have hsplit :
        (∑ j : Fin 14,
          (![1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0] : Fin 14 → Polynomial ℤ) j *
            if basisConcatIdx i j = r then
              Polynomial.X ^ basisConcatLoopTable i j
            else 0) =
        ((stepEntryCoeff 0 i r : Polynomial ℤ) +
          (stepEntryCoeff 1 i r : Polynomial ℤ) * Polynomial.X +
          (stepEntryCoeff 2 i r : Polynomial ℤ) * Polynomial.X ^ 2) := by
      simp only [stepEntryCoeff, Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_one,
        Int.cast_zero, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hg : ((![1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0] : Fin 14 → ℤ) j : Polynomial ℤ) =
          (![1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0] : Fin 14 → Polynomial ℤ) j := by
        fin_cases j <;> simp
      rw [hg]
      have h012 : basisConcatLoopTable i j ≤ 2 := hloop_le i j
      change _ * (if basisConcatIdxTable i j = r then _ else 0) = _
      by_cases hidx : basisConcatIdxTable i j = r
      · simp only [hidx, ↓reduceIte, true_and]
        rcases Nat.le_succ_iff.mp h012 with h01 | h2
        · rcases Nat.le_succ_iff.mp h01 with h0 | h1
          · have hzero : basisConcatLoopTable i j = 0 := by omega
            simp [hzero]
          · simp [h1]
        · simp [h2]
      · simp [hidx]
    have hs0 : ((0 : Polynomial ℤ).coeff 0 : Polynomial ℤ) +
        ((0 : Polynomial ℤ).coeff 1 : Polynomial ℤ) * Polynomial.X +
        ((0 : Polynomial ℤ).coeff 2 : Polynomial ℤ) * Polynomial.X ^ 2 = 0 := by simp
    have hs1 : ((1 : Polynomial ℤ).coeff 0 : Polynomial ℤ) +
        ((1 : Polynomial ℤ).coeff 1 : Polynomial ℤ) * Polynomial.X +
        ((1 : Polynomial ℤ).coeff 2 : Polynomial ℤ) * Polynomial.X ^ 2 = 1 := by
      simp [Polynomial.coeff_one]
    have hs2 : (((Polynomial.X + 1 : Polynomial ℤ).coeff 0 : Polynomial ℤ) +
        ((Polynomial.X + 1 : Polynomial ℤ).coeff 1 : Polynomial ℤ) * Polynomial.X +
        ((Polynomial.X + 1 : Polynomial ℤ).coeff 2 : Polynomial ℤ) * Polynomial.X ^ 2) =
        Polynomial.X + 1 := by
      simp [Polynomial.coeff_one, Polynomial.coeff_X_of_ne_one]
      ring
    have hs3 : (((Polynomial.X + 2 : Polynomial ℤ).coeff 0 : Polynomial ℤ) +
        ((Polynomial.X + 2 : Polynomial ℤ).coeff 1 : Polynomial ℤ) * Polynomial.X +
        ((Polynomial.X + 2 : Polynomial ℤ).coeff 2 : Polynomial ℤ) * Polynomial.X ^ 2) =
        Polynomial.X + 2 := by
      simp [Polynomial.coeff_X_of_ne_one]
      ring
    have hs4 : (((Polynomial.X ^ 2 + 3 * Polynomial.X + 3 : Polynomial ℤ).coeff 0 :
        Polynomial ℤ) +
        ((Polynomial.X ^ 2 + 3 * Polynomial.X + 3 : Polynomial ℤ).coeff 1 : Polynomial ℤ) *
          Polynomial.X +
        ((Polynomial.X ^ 2 + 3 * Polynomial.X + 3 : Polynomial ℤ).coeff 2 : Polynomial ℤ) *
          Polynomial.X ^ 2) = Polynomial.X ^ 2 + 3 * Polynomial.X + 3 := by
      simp [Polynomial.coeff_X_of_ne_one, Polynomial.coeff_X_pow]
      ring
    have hs5 : (((Polynomial.X ^ 2 + 3 * Polynomial.X + 2 : Polynomial ℤ).coeff 0 :
        Polynomial ℤ) +
        ((Polynomial.X ^ 2 + 3 * Polynomial.X + 2 : Polynomial ℤ).coeff 1 : Polynomial ℤ) *
          Polynomial.X +
        ((Polynomial.X ^ 2 + 3 * Polynomial.X + 2 : Polynomial ℤ).coeff 2 : Polynomial ℤ) *
          Polynomial.X ^ 2) = Polynomial.X ^ 2 + 3 * Polynomial.X + 2 := by
      simp [Polynomial.coeff_X_of_ne_one, Polynomial.coeff_X_pow]
      ring
    rw [hsplit, stepEntryCoeff_eq_statesMatrix14 0 (by omega) i r,
      stepEntryCoeff_eq_statesMatrix14 1 (by omega) i r,
      stepEntryCoeff_eq_statesMatrix14 2 (by omega) i r]
    simp only [statesMatrix14_def]
    fin_cases i <;> fin_cases r <;>
      dsimp only <;>
      simp only [vecCons14_apply, hs0, hs1, hs2, hs3, hs4, hs5]
  have hstep : ∀ (v : Fin 14 → Polynomial ℤ) (r : Fin 14),
      (∑ i : Fin 14, ∑ j : Fin 14,
        v i * (![1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0] : Fin 14 → Polynomial ℤ) j *
          (if basisConcat (basisG i) (basisG j) = basisG r then
            Polynomial.X ^ basisConcatLoopCount (basisG i) (basisG j)
          else 0)) =
      ((statesMatrix14 Polynomial.X).mulVec v) r := by
    intro v r
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mul_assoc, ← Finset.mul_sum, hentry]
    exact mul_comm (v i) _
  funext r
  change (fundamentalTangle.iterConcat (n + 1)).coeff r = _
  rw [FourTangle.iterConcat_succ, hcast,
    FourTangle.coeff_concat (isPlanarTangle_fundamentalTangle_iterConcat n)
      isPlanarTangle_fundamentalTangle]
  have hG : ∀ j : Fin 14, fundamentalTangle.coeff j =
      (![1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0] : Fin 14 → Polynomial ℤ) j := fun j ↦
    congrFun fundamentalTangle_bracketVec j
  simp_rw [hG]
  rw [FourTangle.bracketVec_def]
  exact hstep _ r

/-- Initial bracket vector $A_0 = (1, 0, \dots, 0)^\intercal$ for $G_0 = g_1$ (`main.tex:641`). -/
@[expose] noncomputable def fundamentalInitVec14 : Fin 14 → Polynomial ℤ :=
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem fundamentalInitVec14_def :
    fundamentalInitVec14 = ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

theorem fundamentalTangle_iterConcat_bracketVec_zero :
    (fundamentalTangle.iterConcat 0).bracketVec = fundamentalInitVec14 := by
  funext r
  change (fundamentalTangle.iterConcat 0).coeff r = fundamentalInitVec14 r
  have h0 : (fundamentalTangle.iterConcat 0).coeff r = (basisTangle 0).coeff r := by
    rw [FourTangle.iterConcat_zero]
  have hsub : Subsingleton (Fin (0 * 3) → Bool) :=
    ⟨fun a b ↦ funext fun i ↦ False.elim (by have := i.isLt; simp at this)⟩
  have hb : (basisTangle 0).stateBasis default = basisG 0 := by
    refine Subtype.ext (Equiv.ext fun x ↦ ?_); fin_cases x <;> decide
  have hl : (basisTangle 0).stateLoopCount default = 0 := by decide
  rw [h0, FourTangle.coeff_def,
    Finset.sum_eq_single default
      (fun b _ hne ↦ False.elim (hne (hsub.elim b default)))
      (fun hm ↦ False.elim (hm (Finset.mem_univ default))),
    hb, hl]
  simp only [basisG_injective.eq_iff, pow_zero]
  fin_cases r <;> simp [fundamentalInitVec14]

/-- Matrix power form $A_n = M^n A_0$ (`main.tex:640`). -/
theorem fundamentalTangle_iterConcat_bracketVec (n : ℕ) :
    (fundamentalTangle.iterConcat n).bracketVec =
      ((statesMatrix14 Polynomial.X) ^ n).mulVec fundamentalInitVec14 := by
  induction n with
  | zero => rw [fundamentalTangle_iterConcat_bracketVec_zero, pow_zero, Matrix.one_mulVec]
  | succ n ih =>
    rw [fundamentalTangle_iterConcat_bracketVec_succ, ih, pow_succ', Matrix.mulVec_mulVec]

end Table2AndLemmas42_43

section Lemma44AndTheorem45

/-- Lemma 4.4: for any planar 4-tangle `T`, the bracket
polynomial of its numerator closure $\overline{T}$ expands as
$\langle \overline{T} \rangle = \sum_{i=1}^{14} a_i(T) \langle \overline{g_i} \rangle$. -/
theorem shadowBracket_closure_of_planar {m : ℕ} {T : FourTangle m} (hT : IsPlanarTangle T) :
    shadowBracket T.closure =
      ∑ i : Fin 14, T.coeff i * Polynomial.X ^ closureLoopCount (basisG i) := by
  rw [shadowBracket_def]
  refine (Fintype.sum_bijective (fun s : Fin m → Bool ↦ fun i ↦ !s i)
    (Function.Involutive.bijective fun s ↦ by funext i; simp)
    (fun s ↦ Polynomial.X ^ T.closure.stateLoopCount s)
    (fun s ↦ Polynomial.X ^ (T.stateLoopCount s + closureLoopCount (T.stateBasis s)))
    (fun s ↦ ?_)).trans ?_
  · let s' : Fin m → Bool := fun i ↦ !s i
    let Im := T.localSmoothingTurn s'
    let I8 := closureMatching.val
    have hIm : ∀ h, Im (Im h) = h := T.localSmoothingTurn_apply_apply s'
    have hIm_ne : ∀ h, Im h ≠ h := T.localSmoothingTurn_ne s'
    have hI8 : ∀ b, I8 (I8 b) = b := closureMatching.apply_apply
    have hI8_ne : ∀ b, I8 b ≠ b := closureMatching.apply_ne
    have hchoice : T.closure.smoothingChoice s = s' := by
      funext i
      have hov : T.closure.overPair i = false := rfl
      cases hs : s i <;> simp [s', hs, hov]
    have hperm : T.closure.statePerm s =
        Im * (glueMatching T.edgePair I8 hI8 hI8_ne).val := by
      rw [statePerm_def, hchoice]
      change T.closure.smoothingTurn s' *
          (glueMatching T.edgePair closureMatching.val
            closureMatching.apply_apply closureMatching.apply_ne).val =
        Im * (glueMatching T.edgePair I8 hI8 hI8_ne).val
      congr 1
      ext h
      simp only [smoothingTurn_def, FourTangle.localSmoothingTurn_def, FourTangle.closure_def,
        Im]
    have hsc1 : orbitCount (T.closure.statePerm s) / 2 =
        glueLoopCount Fin.val
          (congrPM (Equiv.emptySum Empty (Fin (4 * m))).symm
            (glueMatching T.edgePair I8 hI8 hI8_ne)) Im := by
      rw [hperm]
      exact orbitCount_involutive_mul_div_two Fin.val Fin.val_injective
        Im (glueMatching T.edgePair I8 hI8 hI8_ne).val hIm hIm_ne
        (glueMatching T.edgePair I8 hI8 hI8_ne).apply_apply
        (glueMatching T.edgePair I8 hI8 hI8_ne).apply_ne
    let E' := congrPM (Equiv.sumComm (Fin (4 * m)) (Fin 8)) T.edgePair
    have hsc2 : closureLoopCount (T.stateBasis s') =
        glueLoopCount Fin.val
          (congrPM (Equiv.emptySum (Fin 0) (Fin 8)).symm (glueMatching E' Im hIm hIm_ne)) I8 := by
      have heq : congrPM (Equiv.emptySum (Fin 0) (Fin 8)).symm (glueMatching E' Im hIm hIm_ne) =
          sumEmptyMatching (T.stateBasis s') := by
        refine Subtype.ext (Equiv.ext fun z ↦ ?_)
        rcases z with e | b
        · exact Fin.elim0 e
        · rw [FourTangle.stateBasis_def]; rfl
      rw [closureLoopCount_def, heq]
    let rank8m : Fin 8 ⊕ Fin (4 * m) → ℕ :=
      Sum.elim (fun b : Fin 8 ↦ b.val) (fun h : Fin (4 * m) ↦ h.val + 8)
    have hrank8m : Function.Injective rank8m := by
      intro x y h
      rcases x with b₁ | h₁ <;> rcases y with b₂ | h₂ <;> simp [rank8m] at h ⊢ <;> omega
    let rankm8 : Fin (4 * m) ⊕ Fin 8 → ℕ :=
      Sum.elim (fun h : Fin (4 * m) ↦ h.val + 8) (fun b : Fin 8 ↦ b.val)
    have hrankm8 : Function.Injective rankm8 := by
      intro x y h
      rcases x with h₁ | b₁ <;> rcases y with h₂ | b₂ <;> simp [rankm8] at h ⊢ <;> omega
    let e1 : Fin (4 * m) ⊕ Fin 8 ≃ (Empty ⊕ Fin (4 * m)) ⊕ Fin 8 :=
      (Equiv.emptySum Empty (Fin (4 * m) ⊕ Fin 8)).symm.trans
        (Equiv.sumAssoc Empty (Fin (4 * m)) (Fin 8)).symm
    let e2 : Fin 8 ⊕ Fin (4 * m) ≃ (Fin 0 ⊕ Fin 8) ⊕ Fin (4 * m) :=
      (Equiv.emptySum (Fin 0) (Fin 8 ⊕ Fin (4 * m))).symm.trans
        (Equiv.sumAssoc (Fin 0) (Fin 8) (Fin (4 * m))).symm
    have ha1 :=
      glueLoopCount_sumAssoc Fin.val Fin.val_injective Fin.val Fin.val_injective rankm8 hrankm8
        (congrPM e1 T.edgePair) Im I8 hIm hIm_ne hI8 hI8_ne
    have ha2 :=
      glueLoopCount_sumAssoc Fin.val Fin.val_injective Fin.val Fin.val_injective rank8m hrank8m
        (congrPM e2 E') I8 Im hI8 hI8_ne hIm hIm_ne
    let emptyFin0 : Empty ≃ Fin 0 := Equiv.equivOfIsEmpty Empty (Fin 0)
    have hswap_loop : glueLoopCount rankm8
        (congrPM (Equiv.sumAssoc Empty (Fin (4 * m)) (Fin 8)) (congrPM e1 T.edgePair))
        (Perm.sumCongr Im I8) =
        glueLoopCount rank8m
          (congrPM (Equiv.sumAssoc (Fin 0) (Fin 8) (Fin (4 * m))) (congrPM e2 E'))
          (Perm.sumCongr I8 Im) := by
      have hc := glueLoopCount_congr_sum emptyFin0
        (Equiv.sumComm (Fin (4 * m)) (Fin 8))
        rankm8 hrankm8 rank8m hrank8m
        (congrPM (Equiv.sumAssoc Empty (Fin (4 * m)) (Fin 8)) (congrPM e1 T.edgePair))
        (Perm.sumCongr Im I8)
        (fun x ↦ by rcases x with a | b <;> simp [hIm, hI8])
        (fun x hx ↦ by
          rcases x with a | b
          · exact hIm_ne a (Sum.inl.inj hx)
          · exact hI8_ne b (Sum.inr.inj hx))
      have heqE : congrPM
          (Equiv.sumCongr emptyFin0 (Equiv.sumComm (Fin (4 * m)) (Fin 8)))
          (congrPM (Equiv.sumAssoc Empty (Fin (4 * m)) (Fin 8)) (congrPM e1 T.edgePair)) =
          congrPM (Equiv.sumAssoc (Fin 0) (Fin 8) (Fin (4 * m))) (congrPM e2 E') := by
        refine Subtype.ext (Equiv.ext fun z ↦ ?_)
        rcases z with e | (b | h)
        · exact Fin.elim0 e
        · cases hval : T.edgePair.val (Sum.inr b) <;>
            simp [E', e1, e2, Equiv.sumComm, Equiv.emptySum, Equiv.sumAssoc, hval]
        · cases hval : T.edgePair.val (Sum.inl h) <;>
            simp [E', e1, e2, Equiv.sumComm, Equiv.emptySum, Equiv.sumAssoc, hval]
      have heqI : (Equiv.sumComm (Fin (4 * m)) (Fin 8)).permCongr (Perm.sumCongr Im I8) =
          Perm.sumCongr I8 Im := by
        ext x; rcases x with a | b <;> rfl
      rw [heqI, heqE] at hc
      exact hc.symm
    have he1_sum : congrPM e1 T.edgePair =
        congrPM (Equiv.sumCongr (Equiv.emptySum Empty (Fin (4 * m))).symm (Equiv.refl (Fin 8)))
          T.edgePair := by
      refine Subtype.ext (Equiv.ext fun z ↦ ?_)
      rcases z with (e | h) | b
      · exact e.elim
      · rfl
      · rfl
    have he2_sum : congrPM e2 E' =
        congrPM (Equiv.sumCongr (Equiv.emptySum (Fin 0) (Fin 8)).symm (Equiv.refl (Fin (4 * m))))
          E' := by
      refine Subtype.ext (Equiv.ext fun z ↦ ?_)
      rcases z with (e | b) | h
      · exact Fin.elim0 e
      · rfl
      · rfl
    have hg1 : glueLoopCount Fin.val (congrPM e1 T.edgePair) I8 =
        glueLoopCount Fin.val T.edgePair I8 := by
      rw [he1_sum]
      have hc := glueLoopCount_congr_sum
        (Equiv.emptySum Empty (Fin (4 * m))).symm (Equiv.refl (Fin 8))
        Fin.val Fin.val_injective Fin.val Fin.val_injective
        T.edgePair I8 hI8 hI8_ne
      simpa using hc
    have hg2 : glueLoopCount Fin.val (congrPM e2 E') Im =
        glueLoopCount Fin.val E' Im := by
      rw [he2_sum]
      have hc := glueLoopCount_congr_sum
        (Equiv.emptySum (Fin 0) (Fin 8)).symm (Equiv.refl (Fin (4 * m)))
        Fin.val Fin.val_injective Fin.val Fin.val_injective
        E' Im hIm hIm_ne
      simpa using hc
    have hm1 : glueMatching (congrPM e1 T.edgePair) I8 hI8 hI8_ne =
        congrPM (Equiv.emptySum Empty (Fin (4 * m))).symm
          (glueMatching T.edgePair I8 hI8 hI8_ne) := by
      rw [he1_sum]
      have hc := glueMatching_congr_sum
        (Equiv.emptySum Empty (Fin (4 * m))).symm (Equiv.refl (Fin 8))
        T.edgePair I8 hI8 hI8_ne hI8 hI8_ne
      change glueMatching _ ((1 : Equiv.Perm (Fin 8)) * I8 * (1 : Equiv.Perm (Fin 8))⁻¹) _ _ = _
        at hc
      simp only [one_mul, inv_one, mul_one] at hc
      exact hc
    have hm2 : glueMatching (congrPM e2 E') Im hIm hIm_ne =
        congrPM (Equiv.emptySum (Fin 0) (Fin 8)).symm (glueMatching E' Im hIm hIm_ne) := by
      rw [he2_sum]
      have hc := glueMatching_congr_sum
        (Equiv.emptySum (Fin 0) (Fin 8)).symm (Equiv.refl (Fin (4 * m)))
        E' Im hIm hIm_ne hIm hIm_ne
      change glueMatching _
        ((1 : Equiv.Perm (Fin (4 * m))) * Im * (1 : Equiv.Perm (Fin (4 * m)))⁻¹) _ _ = _ at hc
      simp only [one_mul, inv_one, mul_one] at hc
      exact hc
    rw [hm1] at ha1
    rw [hm2] at ha2
    rw [stateLoopCount_def, FourTangle.stateLoopCount_def, hsc1, hsc2, FourTangle.closure_def]
    dsimp only [s', E', Im, I8] at ha1 ha2 hswap_loop hg1 hg2 ⊢
    congr 1
    omega
  · simp_rw [FourTangle.coeff_def, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    obtain ⟨i₀, hi₀⟩ := hT s
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀, pow_add]
    · intro i _ hne
      by_cases hs' : T.stateBasis s = basisG i
      · exact False.elim (hne (basisG_injective (hs'.symm.trans hi₀)))
      · simp [hs']
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i₀))

/-- Closure weight vector
$v_c(x) = (x^2, x^3, x, x^3, x^2, x^2, x^2, x^2, x^3, x^2, x^4, x^3, x^3, x^3)$
giving $\langle \overline{g_i} \rangle$ for $i = 1, \dots, 14$ (`main.tex:715-717`). -/
@[expose] noncomputable def closureWeightVec14 (x : Polynomial ℤ) : Fin 14 → Polynomial ℤ :=
  ![x ^ 2, x ^ 3, x, x ^ 3, x ^ 2, x ^ 2, x ^ 2, x ^ 2, x ^ 3, x ^ 2, x ^ 4, x ^ 3, x ^ 3, x ^ 3]

theorem closureWeightVec14_def (x : Polynomial ℤ) :
    closureWeightVec14 x =
      ![x ^ 2, x ^ 3, x, x ^ 3, x ^ 2, x ^ 2, x ^ 2, x ^ 2,
        x ^ 3, x ^ 2, x ^ 4, x ^ 3, x ^ 3, x ^ 3] := rfl

/-- Lemma 4.4:
$\langle \overline{G_n} \rangle = a_{11}^{(n)} x^4 +
(a_2^{(n)} + a_4^{(n)} + a_9^{(n)} + a_{12}^{(n)} + a_{13}^{(n)} + a_{14}^{(n)}) x^3 +
(a_1^{(n)} + a_5^{(n)} + a_6^{(n)} + a_7^{(n)} + a_8^{(n)} + a_{10}^{(n)}) x^2 +
a_3^{(n)} x$. -/
theorem shadowBracket_fundamentalTangle_iterConcat_closure (n : ℕ) :
    shadowBracket (fundamentalTangle.iterConcat n).closure =
      dotProduct (closureWeightVec14 Polynomial.X) (fundamentalTangle.iterConcat n).bracketVec := by
  rw [shadowBracket_closure_of_planar (isPlanarTangle_fundamentalTangle_iterConcat n)]
  have hcl : ∀ i : Fin 14, closureLoopCount (basisG i) =
      (![2, 3, 1, 3, 2, 2, 2, 2, 3, 2, 4, 3, 3, 3] : Fin 14 → ℕ) i := fun i ↦
    congrFun closureLoopCount_basisG i
  simp_rw [hcl]
  rw [FourTangle.bracketVec_def]
  simp only [dotProduct, closureWeightVec14,
    Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one]
  ring

/-- The closure functional $v_c^\intercal$ annihilates the minimal polynomial
$M^2 - (x + 2)^2 M + (x + 1)^3 I$ of the $2 \times 2$ Celtic states matrix on the
$14 \times 14$ states matrix $M = \mathrm{statesMatrix14}(x)$. -/
theorem closureWeightVec14_vecMul_rec2 (x : Polynomial ℤ) :
    vecMul (vecMul (closureWeightVec14 x) (statesMatrix14 x)) (statesMatrix14 x) =
      (x + 2) ^ 2 • vecMul (closureWeightVec14 x) (statesMatrix14 x) -
        (x + 1) ^ 3 • closureWeightVec14 x := by
  let w : Fin 14 → Polynomial ℤ :=
    ![x, x ^ 2, x, x ^ 2, x, x ^ 2, x ^ 2, x, x ^ 2, x ^ 2, x ^ 3, x ^ 3, x ^ 2, x ^ 2]
  have hvM : vecMul (closureWeightVec14 x) (statesMatrix14 x) = (x + 1) ^ 3 • w := by
    rw [statesMatrix14_def]
    funext j
    fin_cases j <;>
      simp only [Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, closureWeightVec14, w,
        Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton,
        Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
        vecCons14_apply] <;>
      ring
  have hwM : vecMul w (statesMatrix14 x) = (x + 2) ^ 2 • w - closureWeightVec14 x := by
    rw [statesMatrix14_def]
    funext j
    fin_cases j <;>
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct,
        closureWeightVec14, w,
        Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton,
        Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
        vecCons14_apply] <;>
      ring
  have hsmul : ∀ (c : Polynomial ℤ) (u : Fin 14 → Polynomial ℤ),
      vecMul (c • u) (statesMatrix14 x) = c • vecMul u (statesMatrix14 x) := fun c u ↦ by
    funext j
    simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [hvM, hsmul, hwM, smul_sub, smul_smul, mul_comm ((x + 1) ^ 3), ← smul_smul]

/-- Second-order linear recurrence for $\langle \overline{G_n} \rangle$:
$\langle \overline{G_{n+2}} \rangle = (x + 2)^2 \langle \overline{G_{n+1}} \rangle -
(x + 1)^3 \langle \overline{G_n} \rangle$. -/
theorem shadowBracket_fundamentalTangle_iterConcat_closure_rec2 (n : ℕ) :
    shadowBracket (fundamentalTangle.iterConcat (n + 2)).closure =
      (Polynomial.X + 2) ^ 2 * shadowBracket (fundamentalTangle.iterConcat (n + 1)).closure -
        (Polynomial.X + 1) ^ 3 * shadowBracket (fundamentalTangle.iterConcat n).closure := by
  rw [shadowBracket_fundamentalTangle_iterConcat_closure,
    shadowBracket_fundamentalTangle_iterConcat_closure,
    shadowBracket_fundamentalTangle_iterConcat_closure,
    fundamentalTangle_iterConcat_bracketVec_succ,
    fundamentalTangle_iterConcat_bracketVec_succ,
    Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
    closureWeightVec14_vecMul_rec2, sub_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul]

/-- Theorem 4.5 (`\label{thm:bracketrelation}`, `main.tex:751`):
for every $n \ge 0$ (representing $n_{\mathrm{paper}} = n + 1 \ge 1$), the bracket polynomial of the
numerator closure $\overline{G_{n+1}}$ equals $(x + 1)^2 \langle \mathit{CK}_4^{2(n+1)} \rangle$. -/
theorem shadowBracket_fundamentalTangle_iterConcat_closure_eq_celtic (n : ℕ) :
    shadowBracket (fundamentalTangle.iterConcat (n + 1)).closure =
      (Polynomial.X + 1) ^ 2 * shadowBracket (celticShadow n) := by
  have hpair : ∀ k,
      shadowBracket (fundamentalTangle.iterConcat (k + 1)).closure =
        (Polynomial.X + 1) ^ 2 * shadowBracket (celticShadow k) ∧
      shadowBracket (fundamentalTangle.iterConcat (k + 2)).closure =
        (Polynomial.X + 1) ^ 2 * shadowBracket (celticShadow (k + 1)) := by
    intro k
    induction k with
    | zero =>
      have hG1 : shadowBracket (fundamentalTangle.iterConcat 1).closure =
          Polynomial.X * (Polynomial.X + 1) ^ 3 := by
        rw [shadowBracket_fundamentalTangle_iterConcat_closure,
          fundamentalTangle_iterConcat_bracketVec_succ,
          fundamentalTangle_iterConcat_bracketVec_zero, statesMatrix14_def]
        simp only [dotProduct, closureWeightVec14, fundamentalInitVec14,
          Matrix.mulVec, Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton,
          Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one]
        ring
      have hG2 : shadowBracket (fundamentalTangle.iterConcat 2).closure =
          Polynomial.X * (Polynomial.X + 1) ^ 3 * (Polynomial.X ^ 2 + 3 * Polynomial.X + 4) := by
        rw [shadowBracket_fundamentalTangle_iterConcat_closure,
          fundamentalTangle_iterConcat_bracketVec_succ,
          fundamentalTangle_iterConcat_bracketVec_succ,
          fundamentalTangle_iterConcat_bracketVec_zero, statesMatrix14_def]
        simp only [dotProduct, closureWeightVec14, fundamentalInitVec14,
          Matrix.mulVec, Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton,
          Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one]
        ring
      have hCK0 : shadowBracket (celticShadow 0) = Polynomial.X ^ 2 + Polynomial.X :=
        shadowBracket_celticShadow_zero
      have hCK1 : shadowBracket (celticShadow 1) =
          Polynomial.X ^ 4 + 4 * Polynomial.X ^ 3 + 7 * Polynomial.X ^ 2 + 4 * Polynomial.X := by
        rw [shadowBracket_celticShadow_succ, shadowBracket_v21Celtic_succ,
          shadowBracket_celticShadow_zero, shadowBracket_v21Celtic_zero]
        ring
      refine ⟨?_, ?_⟩
      · rw [hG1, hCK0]; ring
      · rw [hG2, hCK1]; ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [shadowBracket_fundamentalTangle_iterConcat_closure_rec2 (k + 1), ih.1, ih.2,
        shadowBracket_celticShadow_succ (k + 1), shadowBracket_v21Celtic_succ (k + 1)]
      have hCKk := shadowBracket_celticShadow_succ k
      linear_combination (Polynomial.X + 1) ^ 3 * hCKk
  exact (hpair n).1

end Lemma44AndTheorem45

end Papers.arxiv_2508_10410

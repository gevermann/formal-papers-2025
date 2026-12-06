module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nassim Athmouni, "Explicit
   Baker--Campbell--Hausdorff Radii in Special Banach--Malcev Algebras of Shifts",
   arXiv:2511.06357, https://arxiv.org/abs/2511.06357v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06357.ShiftModels
public import Papers.arxiv_2511_06357.ShiftAlgebra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Branching, Mixed, Finite-Offset, and Damped Weighted Shift Models

Formalization of the tree-like branching, mixed exponential–polynomial, anisotropic multi-index,
finite-offset, and damped shift models of Section 4.1 and Section 4.3 of Nassim Athmouni,
*Explicit Baker–Campbell–Hausdorff Radii in Special Banach–Malcev Algebras of Shifts*
(`arXiv:2511.06357v1`), under standard Lean axioms:

1. **Tree-like branching**: repaired submultiplicative bound `shiftBracketConst w c ≤ b` and a
   special Banach–Malcev Heisenberg shift counterexample (`shiftBracketConst = 2 > 1` for `b = 1`)
   without submultiplicativity.
2. **Mixed exponential–polynomial, multi-index, and finite-offset models**: `mixedWeight`,
   `multiWeight_ratio_le` (`≤ 2 ^ ∑ j, p j`), the `Δ ≤ 1` finite-offset bound (including `D = {0}`
   and Table 2's `D = {-1, 0, 1}`), the general `D ⊂ ℤ` repaired bound, and a special
   Banach–Malcev counterexample at `D = {3}, p = 1` (`(5 / 2) α^3 > 2 α^3`).
3. **Damped shifts**: `dampedStencil` (`m, n ≥ 1`) with `shiftBracketConst ≤ γ ^ 2`, the un-gated
   radius bound `bchRadius_dampedStencil_ge` (`1 / (4 * K * γ ^ 2) ≤ bchRadius K B`), the sharp
   skew-symmetric refinement `B ≤ γ ^ 3 < γ ^ 2` (refuting the `B = γ ^ 2` equality at
   `main.tex:685` with a special Banach–Malcev witness attaining `B = γ ^ 3`), and the zero-mode
   inclusion analysis (`γ > γ ^ 2` and `1 > γ ^ 2`).

## Main declarations

- `Papers.arxiv_2511_06357.tsum_treeBranching_le`,
  `Papers.arxiv_2511_06357.shiftBracketConst_treeBranching_le`,
  `Papers.arxiv_2511_06357.exists_treeBranching_gt_of_not_submult`
- `Papers.arxiv_2511_06357.mixedWeight`, `Papers.arxiv_2511_06357.multiWeight`,
  `Papers.arxiv_2511_06357.shiftBracketConst_mixedWeight_stdStencil_le`,
  `Papers.arxiv_2511_06357.multiWeight_ratio_le`,
  `Papers.arxiv_2511_06357.shiftBracketConst_finiteOffset_le_of_le_one`,
  `Papers.arxiv_2511_06357.finiteOffset_table2_exact`,
  `Papers.arxiv_2511_06357.shiftBracketConst_finiteOffset_le_general`,
  `Papers.arxiv_2511_06357.exists_finiteOffset_gt_paper_bound`
- `Papers.arxiv_2511_06357.dampedStencil`,
  `Papers.arxiv_2511_06357.localBracketRatio_dampedStencil`,
  `Papers.arxiv_2511_06357.shiftBracketConst_dampedStencil_le`,
  `Papers.arxiv_2511_06357.bchRadius_dampedStencil_ge`,
  `Papers.arxiv_2511_06357.shiftBracketConst_dampedStencil_le_cube_of_skew`,
  `Papers.arxiv_2511_06357.shiftBracketConst_dampedStencil_eq_cube`,
  `Papers.arxiv_2511_06357.exists_special_dampedShift_eq_cube`,
  `Papers.arxiv_2511_06357.dampedStencil_zeroMode_remarks`

## Source correspondence

- `main.tex` (`arXiv:2511.06357v1`), Section 4.1 (lines 505–662)
  and Section 4.3 (lines 685–686).
-/

public noncomputable section

open Set SequenceSpace
open scoped BigOperators

namespace Papers.arxiv_2511_06357

/-! ### 1. Tree-like branching: repaired bound and non-submultiplicative counterexample -/

/-- Under monotone positive weights and at most `b` nonzero outputs `k ≤ m + n` with `|c m n k| ≤
1`, the generator sum satisfies `∑' k, |c m n k| * w k ≤ b * w (m + n)`. -/
theorem tsum_treeBranching_le {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) (hmono : Monotone w)
    {c : ℕ → ℕ → ℕ → ℝ} {b : ℕ} (hc_abs : ∀ m n k : ℕ, |c m n k| ≤ 1)
    (hbranch : ∀ m n : ℕ, ∃ F : Finset ℕ,
      F.card ≤ b ∧ (∀ k ∉ F, c m n k = 0) ∧ (∀ k ∈ F, k ≤ m + n))
    (m n : ℕ) :
    (∑' k : ℕ, |c m n k| * w k) ≤ (b : ℝ) * w (m + n) := by
  rcases hbranch m n with ⟨F, hcard, hzero, hdeg⟩
  rw [tsum_eq_sum (s := F) fun k hk ↦ by rw [hzero k hk, abs_zero, zero_mul]]
  calc (∑ k ∈ F, |c m n k| * w k)
      ≤ ∑ _k ∈ F, 1 * w (m + n) := Finset.sum_le_sum fun k hk ↦
        mul_le_mul (hc_abs m n k) (hmono (hdeg k hk)) (hw k).le zero_le_one
    _ = (F.card : ℝ) * w (m + n) := by simp
    _ ≤ (b : ℝ) * w (m + n) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (hw (m + n)).le

/-- **Repaired tree-like branching bound**: if `w` is positive, monotone, and submultiplicative
(`w (m + n) ≤ w m * w n`), and each generator bracket has at most `b` nonzero outputs `k ≤ m + n`
with `|c m n k| ≤ 1`, then `shiftBracketConst w c ≤ b`. -/
theorem shiftBracketConst_treeBranching_le {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) (hmono : Monotone w)
    (hsub : ∀ m n : ℕ, w (m + n) ≤ w m * w n) {c : ℕ → ℕ → ℕ → ℝ} {b : ℕ}
    (hc_abs : ∀ m n k : ℕ, |c m n k| ≤ 1)
    (hbranch : ∀ m n : ℕ, ∃ F : Finset ℕ,
      F.card ≤ b ∧ (∀ k ∉ F, c m n k = 0) ∧ (∀ k ∈ F, k ≤ m + n)) :
    BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2) ∧
      shiftBracketConst w c ≤ (b : ℝ) := by
  refine shiftBracketConst_le_of_forall fun m n ↦ ?_
  rw [localBracketRatio_apply, div_le_iff₀ (mul_pos (hw m) (hw n))]
  have h1 := tsum_treeBranching_le hw hmono hc_abs hbranch m n
  have h2 := mul_le_mul_of_nonneg_left (hsub m n) (Nat.cast_nonneg (α := ℝ) b)
  linarith

private def heisenbergStencil (i j k₀ m n k : ℕ) : ℝ :=
  if m = i ∧ n = j ∧ k = k₀ then 1 else if m = j ∧ n = i ∧ k = k₀ then -1 else 0

private lemma summable_heisenbergStencil (w : ℕ → ℝ) (i j k₀ m n : ℕ) :
    Summable fun k : ℕ ↦ |heisenbergStencil i j k₀ m n k| * w k :=
  summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ by
    have hne : k ≠ k₀ := Finset.notMem_singleton.mp hk
    simp only [heisenbergStencil]; split_ifs <;> simp <;> omega

private lemma localBracketRatio_heisenbergStencil (w : ℕ → ℝ) (i j k₀ : ℕ) (hij : i ≠ j)
    (m n : ℕ) :
    localBracketRatio w (heisenbergStencil i j k₀) m n =
      if (m = i ∧ n = j) ∨ (m = j ∧ n = i) then w k₀ / (w m * w n) else 0 := by
  rw [localBracketRatio_apply, tsum_eq_single k₀]
  · by_cases h1 : m = i ∧ n = j
    · simp [heisenbergStencil, h1.1, h1.2]
    · by_cases h2 : m = j ∧ n = i
      · simp [heisenbergStencil, h2.1, h2.2, hij.symm]
      · simp [heisenbergStencil, h1, h2]
  · intro k hk; simp only [heisenbergStencil]; split_ifs <;> simp <;> omega

private lemma bddAbove_heisenbergStencil {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) (i j k₀ : ℕ)
    (hij : i ≠ j) :
    BddAbove (Set.range fun p : ℕ × ℕ ↦
      localBracketRatio w (heisenbergStencil i j k₀) p.1 p.2) := by
  refine (shiftBracketConst_le_of_forall (M := w k₀ / (w i * w j)) fun m n ↦ ?_).1
  rw [localBracketRatio_heisenbergStencil w i j k₀ hij]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_rfl
    · rw [mul_comm]
  · exact div_nonneg (hw k₀).le (mul_pos (hw i) (hw j)).le

private lemma shiftBracket_heisenbergStencil_apply {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) (i j k₀ : ℕ)
    (hij : i ≠ j) (x y : ShiftSpace w hw) (k : ℕ) :
    shiftBracket w hw (heisenbergStencil i j k₀) (summable_heisenbergStencil w i j k₀)
        (bddAbove_heisenbergStencil hw i j k₀ hij) x y k =
      if k = k₀ then x i * y j - x j * y i else 0 := by
  rw [shiftBracket_apply]
  by_cases hk : k = k₀
  · subst hk; simp only [↓reduceIte]
    have hsupp : ∀ p ∉ ({(i, j), (j, i)} : Finset (ℕ × ℕ)),
        x p.1 * y p.2 * heisenbergStencil i j k p.1 p.2 k = 0 := by
      rintro ⟨m, n⟩ hp
      have hij' : ¬ (m = i ∧ n = j) := fun h ↦ hp (by simp [h.1, h.2])
      have hji' : ¬ (m = j ∧ n = i) := fun h ↦ hp (by simp [h.1, h.2])
      simp only [heisenbergStencil]; split_ifs <;> simp <;> omega
    have hne : (i, j) ≠ (j, i) := fun h ↦ hij (Prod.mk.inj h).1
    rw [tsum_eq_sum hsupp, Finset.sum_pair hne]
    simp [heisenbergStencil, hij]; ring
  · simp only [hk, ↓reduceIte]
    have hzero : (fun p : ℕ × ℕ ↦ x p.1 * y p.2 * heisenbergStencil i j k₀ p.1 p.2 k) = 0 := by
      ext ⟨m, n⟩; simp only [Pi.zero_apply, heisenbergStencil]; split_ifs <;> simp <;> omega
    rw [hzero]; exact tsum_zero

private lemma heisenberg_special_package {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) (i j k₀ : ℕ)
    (hij : i ≠ j) (hik : i ≠ k₀) (hjk : j ≠ k₀) :
    ∃ (hRing : NormedMalcevRing (ShiftSpace w hw))
      (hAlg : @NormedMalcevAlgebra ℝ _ (ShiftSpace w hw) hRing)
      (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |heisenbergStencil i j k₀ m n k| * w k)
      (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦
        localBracketRatio w (heisenbergStencil i j k₀) p.1 p.2)),
      (∀ x y : ShiftSpace w hw, @Bracket.bracket _ _ hRing.toBracket x y =
        shiftBracket w hw (heisenbergStencil i j k₀) hc_sum hB x y) ∧
      @IsSpecialMalcev ℝ (ShiftSpace w hw) _ hRing.toMalcevRing
        (@NormedMalcevAlgebra.toMalcevAlgebra ℝ _ (ShiftSpace w hw) hRing hAlg) := by
  have hc_skew : ∀ m n k : ℕ,
      heisenbergStencil i j k₀ m n k = -heisenbergStencil i j k₀ n m k := fun m n k ↦ by
    simp only [heisenbergStencil]; split_ifs <;> norm_num <;> omega
  let hc := summable_heisenbergStencil w i j k₀
  let hB := bddAbove_heisenbergStencil hw i j k₀ hij
  have h2 : ∀ a b d : ShiftSpace w hw,
      shiftBracket w hw (heisenbergStencil i j k₀) hc hB
        (shiftBracket w hw (heisenbergStencil i j k₀) hc hB a b) d = 0 := fun a b d ↦ by
    ext k
    rw [shiftBracket_heisenbergStencil_apply hw i j k₀ hij,
      shiftBracket_heisenbergStencil_apply hw i j k₀ hij _ _ i,
      shiftBracket_heisenbergStencil_apply hw i j k₀ hij _ _ j,
      SequenceSpace.WeightedLp.zero_apply]
    simp [hik, hjk]
  have hspan : ∀ x y z : ShiftSpace w hw,
      x ∈ Submodule.span ℝ (Set.range (shiftGen w hw)) →
      y ∈ Submodule.span ℝ (Set.range (shiftGen w hw)) →
      z ∈ Submodule.span ℝ (Set.range (shiftGen w hw)) →
      shiftMalcevJacobian w hw (heisenbergStencil i j k₀) hc hB x y
          (shiftBracket w hw (heisenbergStencil i j k₀) hc hB x z) =
        shiftBracket w hw (heisenbergStencil i j k₀) hc hB
          (shiftMalcevJacobian w hw (heisenbergStencil i j k₀) hc hB x y z) x := by
    intro x y z _ _ _; simp only [shiftMalcevJacobian_apply, h2, add_zero]
    ext k; simp [shiftBracket_apply]
  let hRing := shiftNormedMalcevRingOfSpan w hw (heisenbergStencil i j k₀) hc_skew hc hB hspan
  let hAlg := shiftNormedMalcevAlgebraOfSpan w hw (heisenbergStencil i j k₀) hc_skew hc hB hspan
  have hspec : @IsSpecialMalcev ℝ (ShiftSpace w hw) _ hRing.toMalcevRing
      (@NormedMalcevAlgebra.toMalcevAlgebra ℝ _ (ShiftSpace w hw) hRing hAlg) := by
    let _ := hRing
    let _ := hAlg
    have hadd : ∀ a b : ShiftSpace w hw, ∀ n, (a + b) n = a n + b n := fun _ _ _ ↦ rfl
    have hsmul : ∀ (r : ℝ) (a : ShiftSpace w hw) (n : ℕ), (r • a) n = r * a n := fun _ _ _ ↦ rfl
    have hlie : ∀ (x y : ShiftSpace w hw) (n : ℕ),
        (⁅x, y⁆ : ShiftSpace w hw) n = if n = k₀ then x i * y j - x j * y i else 0 :=
      shiftBracket_heisenbergStencil_apply hw i j k₀ hij
    let mat : ShiftSpace w hw → Matrix (Fin 3) (Fin 3) ℝ :=
      fun x ↦ !![0, x i, x k₀; 0, 0, x j; 0, 0, 0]
    let tail : ShiftSpace w hw → (ℕ → ℝ) :=
      fun x n ↦ if n = i ∨ n = j ∨ n = k₀ then 0 else x n
    let ι : MalcevHom ℝ (ShiftSpace w hw)
        (AltMalcev (Matrix (Fin 3) (Fin 3) ℝ × (ℕ → ℝ))) :=
      { toFun := fun x ↦ AltMalcev.of (mat x, tail x)
        map_add' := fun x y ↦ by
          rw [← AltMalcev.of_add]
          apply congrArg AltMalcev.of
          refine Prod.ext ?_ ?_
          · ext r s; fin_cases r <;> fin_cases s <;> simp [mat, hadd]
          · ext n; by_cases hn : n = i ∨ n = j ∨ n = k₀ <;> simp [tail, hn, hadd]
        map_smul' := fun r x ↦ by
          rw [← AltMalcev.of_smul]
          apply congrArg AltMalcev.of
          refine Prod.ext ?_ ?_
          · ext p q; fin_cases p <;> fin_cases q <;> simp [mat, hsmul]
          · ext n; by_cases hn : n = i ∨ n = j ∨ n = k₀ <;> simp [tail, hn, hsmul]
        map_lie' := fun x y ↦ by
          rw [AltMalcev.lie_def, AltMalcev.toRing_of, AltMalcev.toRing_of]
          apply congrArg AltMalcev.of
          refine Prod.ext ?_ ?_
          · ext r s
            fin_cases r <;> fin_cases s <;> simp [mat, hlie, hik, hjk]; ring
          · ext n
            change tail ⁅x, y⁆ n = tail x n * tail y n - tail y n * tail x n
            rw [mul_comm (tail y n) (tail x n), sub_self]
            simp only [tail, hlie]
            split_ifs with h1 h2
            · rfl
            · exact absurd (Or.inr (Or.inr h2)) h1
            · rfl }
    refine IsSpecialMalcev.of_altMalcevEmbedding ι fun x y hxy ↦ ?_
    have hpair : (mat x, tail x) = (mat y, tail y) := congrArg AltMalcev.toRing hxy
    have hmat := congrArg Prod.fst hpair
    have htail := congrArg Prod.snd hpair
    ext n
    by_cases hni : n = i
    · subst hni; exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 1) hmat
    · by_cases hnj : n = j
      · subst hnj; exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 2) hmat
      · by_cases hnk : n = k₀
        · subst hnk; exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 2) hmat
        · have hn := congrFun htail n
          simp only [tail, hni, hnj, hnk, false_or, ↓reduceIte] at hn
          exact hn
  exact ⟨hRing, hAlg, hc, hB, fun _ _ ↦ rfl, hspec⟩

/-- Counterexample showing that in tree-like branching (`b = 1`, `k ≤ m + n`, `|c| ≤ 1`,
`Monotone w`, `0 < w n`), omitting submultiplicativity allows a genuine special Banach–Malcev Lie
shift algebra with `shiftBracketConst w c = 2 > 1`. -/
theorem exists_treeBranching_gt_of_not_submult :
    ∃ (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (c : ℕ → ℕ → ℕ → ℝ)
      (hRing : NormedMalcevRing (ShiftSpace w hw))
      (hAlg : @NormedMalcevAlgebra ℝ _ (ShiftSpace w hw) hRing)
      (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * w k)
      (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦ localBracketRatio w c p.1 p.2)),
      Monotone w ∧
      (∀ m n k : ℕ, c m n k = -c n m k) ∧
      (∀ m n k : ℕ, |c m n k| ≤ 1) ∧
      (∀ m n : ℕ, ∃ F : Finset ℕ,
        F.card ≤ 1 ∧ (∀ k ∉ F, c m n k = 0) ∧ (∀ k ∈ F, k ≤ m + n)) ∧
      (∀ x y : ShiftSpace w hw, @Bracket.bracket _ _ hRing.toBracket x y =
        shiftBracket w hw c hc_sum hB x y) ∧
      @IsSpecialMalcev ℝ (ShiftSpace w hw) _ hRing.toMalcevRing hAlg.toMalcevAlgebra ∧
      shiftBracketConst w c = 2 := by
  let w : ℕ → ℝ := fun n ↦ if n ≤ 2 then 1 else 2
  have hw : ∀ n : ℕ, 0 < w n := fun n ↦ by dsimp only [w]; split_ifs <;> norm_num
  have hmono : Monotone w := fun m n hmn ↦ by dsimp only [w]; split_ifs <;> norm_num; omega
  obtain ⟨hRing, hAlg, hc_sum, hB, hbr, hspec⟩ :=
    heisenberg_special_package hw 1 2 3 (by decide) (by decide) (by decide)
  refine ⟨w, hw, heisenbergStencil 1 2 3, hRing, hAlg, hc_sum, hB, hmono, ?_, ?_, ?_, hbr,
    hspec, ?_⟩
  · intro m n k; simp only [heisenbergStencil]; split_ifs <;> norm_num <;> omega
  · intro m n k; simp only [heisenbergStencil]; split_ifs <;> norm_num
  · intro m n
    by_cases h : (m = 1 ∧ n = 2) ∨ (m = 2 ∧ n = 1)
    · refine ⟨{3}, by simp, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · have hne : k ≠ 3 := Finset.notMem_singleton.mp hk
        simp [heisenbergStencil, hne]
      · have hk3 : k = 3 := Finset.mem_singleton.mp hk; omega
    · refine ⟨∅, by simp, fun k _ ↦ ?_, fun _ hk ↦ absurd hk (Finset.notMem_empty _)⟩
      simp only [heisenbergStencil]
      split_ifs with h1 h2
      · exact absurd (Or.inl ⟨h1.1, h1.2.1⟩) h
      · exact absurd (Or.inr ⟨h2.1, h2.2.1⟩) h
      · rfl
  · have hle : shiftBracketConst w (heisenbergStencil 1 2 3) ≤ 2 := by
      refine (shiftBracketConst_le_of_forall fun m n ↦ ?_).2
      rw [localBracketRatio_heisenbergStencil w 1 2 3 (by decide)]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [w]
      · norm_num
    refine le_antisymm hle ?_
    rw [shiftBracketConst_def]
    have h12 : localBracketRatio w (heisenbergStencil 1 2 3) 1 2 = 2 := by
      rw [localBracketRatio_heisenbergStencil w 1 2 3 (by decide)]; norm_num [w]
    exact h12 ▸ le_ciSup hB (1, 2)

/-! ### 2. Mixed exponential–polynomial, multi-index, and finite-offset models -/

/-- Mixed exponential–polynomial shift weight `mixedWeight α p n = α ^ n * (1 + n) ^ p`. -/
@[nolint defsWithUnderscore]
def mixedWeight (α p : ℝ) (n : ℕ) : ℝ := α ^ n * (1 + (n : ℝ)) ^ p

/-- Evaluation formula for `mixedWeight`. -/
@[simp, grind =]
theorem mixedWeight_apply (α p : ℝ) (n : ℕ) :
    mixedWeight α p n = α ^ n * (1 + (n : ℝ)) ^ p := by rfl

/-- Positivity of `mixedWeight α p n` for `0 < α`. -/
theorem mixedWeight_pos {α : ℝ} (hα : 0 < α) (p : ℝ) (n : ℕ) : 0 < mixedWeight α p n := by
  rw [mixedWeight_apply]; exact mul_pos (pow_pos hα n) (Real.rpow_pos_of_pos (by positivity) p)

/-- Mixed exponential–polynomial bracket constant bound (`stdStencil`, `0 < α`, `0 ≤ p`):
`shiftBracketConst (mixedWeight α p) (stdStencil ε) ≤ 2 ^ p`. -/
theorem shiftBracketConst_mixedWeight_stdStencil_le {α p : ℝ} (hα : 0 < α) (hp : 0 ≤ p)
    {ε : ℕ → ℕ → ℝ} (hε : ∀ m n : ℕ, |ε m n| ≤ 1) :
    shiftBracketConst (mixedWeight α p) (stdStencil ε) ≤ (2 : ℝ) ^ p := by
  refine (shiftBracketConst_le_of_forall fun m n ↦ ?_).2
  rw [localBracketRatio_stdStencil, mixedWeight_apply, mixedWeight_apply, mixedWeight_apply,
    pow_add, Nat.cast_add, ← add_assoc]
  have hαm : α ^ m ≠ 0 := (pow_pos hα m).ne'
  have hαn : α ^ n ≠ 0 := (pow_pos hα n).ne'
  have hEq : |ε m n| * (α ^ m * α ^ n * (1 + (m : ℝ) + (n : ℝ)) ^ p) /
      (α ^ m * (1 + (m : ℝ)) ^ p * (α ^ n * (1 + (n : ℝ)) ^ p)) =
      |ε m n| * (((1 + (m : ℝ) + (n : ℝ)) ^ p) /
        (((1 + (m : ℝ)) ^ p) * ((1 + (n : ℝ)) ^ p))) := by
    field_simp [hαm, hαn]
  rw [hEq]
  calc |ε m n| * (((1 + (m : ℝ) + (n : ℝ)) ^ p) / (((1 + (m : ℝ)) ^ p) * ((1 + (n : ℝ)) ^ p)))
      ≤ 1 * (2 : ℝ) ^ p :=
        mul_le_mul (hε m n) (polyWeight_ratio_le_two_rpow m n hp) (by positivity) zero_le_one
    _ = (2 : ℝ) ^ p := one_mul _

/-- Anisotropic `d`-dimensional multi-index weight
`multiWeight α p m = ∏ j : Fin d, α j ^ m j * (1 + m j) ^ p j` (Remark 4.5(iii)). -/
@[nolint defsWithUnderscore]
def multiWeight {d : ℕ} (α p : Fin d → ℝ) (m : Fin d → ℕ) : ℝ :=
  ∏ j : Fin d, α j ^ m j * (1 + (m j : ℝ)) ^ p j

/-- Evaluation formula for `multiWeight`. -/
@[simp, grind =]
theorem multiWeight_apply {d : ℕ} (α p : Fin d → ℝ) (m : Fin d → ℕ) :
    multiWeight α p m = ∏ j : Fin d, α j ^ m j * (1 + (m j : ℝ)) ^ p j := by rfl

private lemma rpow_sum_finset {ι : Type*} (s : Finset ι) {a : ℝ} (ha : 0 < a) (f : ι → ℝ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, Real.rpow_add ha, ih]

/-- **Remark 4.5(iii)**: componentwise cancellation of exponential weights and factorization of
polynomial bounds yield `multiWeight α p (m + n) / (multiWeight α p m * multiWeight α p n) ≤
2 ^ (∑ j, p j)`. -/
theorem multiWeight_ratio_le {d : ℕ} {α p : Fin d → ℝ} (hα : ∀ j, 0 < α j) (hp : ∀ j, 0 ≤ p j)
    (m n : Fin d → ℕ) :
    multiWeight α p (m + n) / (multiWeight α p m * multiWeight α p n) ≤
      (2 : ℝ) ^ (∑ j : Fin d, p j) := by
  rw [multiWeight_apply, multiWeight_apply, multiWeight_apply, ← Finset.prod_mul_distrib,
    ← Finset.prod_div_distrib, rpow_sum_finset Finset.univ (by norm_num : (0 : ℝ) < 2) p]
  gcongr with j _
  · intro i _; have := hα i; positivity
  · simp only [Pi.add_apply, pow_add, Nat.cast_add, ← add_assoc]
    have hαm : α j ^ m j ≠ 0 := (pow_pos (hα j) (m j)).ne'
    have hαn : α j ^ n j ≠ 0 := (pow_pos (hα j) (n j)).ne'
    have hEq : α j ^ m j * α j ^ n j * (1 + (m j : ℝ) + (n j : ℝ)) ^ p j /
        (α j ^ m j * (1 + (m j : ℝ)) ^ p j * (α j ^ n j * (1 + (n j : ℝ)) ^ p j)) =
        ((1 + (m j : ℝ) + (n j : ℝ)) ^ p j) /
          (((1 + (m j : ℝ)) ^ p j) * ((1 + (n j : ℝ)) ^ p j)) := by
      field_simp [hαm, hαn]
    rw [hEq]; exact polyWeight_ratio_le_two_rpow (m j) (n j) (hp j)

private lemma tsum_finiteOffset_eq {w : ℕ → ℝ} {c : ℕ → ℕ → ℕ → ℝ} {D : Finset ℤ}
    (hc_off : ∀ m n k : ℕ, c m n k ≠ 0 → ∃ Δ ∈ D, (k : ℤ) = (m : ℤ) + (n : ℤ) + Δ)
    (m n : ℕ) :
    (∑' k : ℕ, |c m n k| * w k) =
      ∑ Δ ∈ D.filter (fun Δ : ℤ ↦ 0 ≤ (m : ℤ) + (n : ℤ) + Δ),
        |c m n ((m : ℤ) + (n : ℤ) + Δ).toNat| * w ((m : ℤ) + (n : ℤ) + Δ).toNat := by
  let D' := D.filter fun Δ : ℤ ↦ 0 ≤ (m : ℤ) + (n : ℤ) + Δ
  let φ : ℤ → ℕ := fun Δ ↦ ((m : ℤ) + (n : ℤ) + Δ).toNat
  have hsupp : ∀ k ∉ D'.image φ, |c m n k| * w k = 0 := fun k hk ↦ by
    by_cases hc0 : c m n k = 0
    · rw [hc0, abs_zero, zero_mul]
    · rcases hc_off m n k hc0 with ⟨Δ, hΔ, hkEq⟩
      have hmem : Δ ∈ D' := Finset.mem_filter.mpr ⟨hΔ, by omega⟩
      have hφ : φ Δ = k := by dsimp only [φ]; rw [← hkEq, Int.toNat_natCast]
      exact absurd (Finset.mem_image.mpr ⟨Δ, hmem, hφ⟩) hk
  have hinj : Set.InjOn φ D' := fun Δ₁ h₁ Δ₂ h₂ hEq ↦ by
    have hcast : (φ Δ₁ : ℤ) = (φ Δ₂ : ℤ) := congrArg Nat.cast hEq
    dsimp only [φ] at hcast
    rw [Int.toNat_of_nonneg (Finset.mem_filter.mp h₁).2,
      Int.toNat_of_nonneg (Finset.mem_filter.mp h₂).2] at hcast
    omega
  rw [tsum_eq_sum hsupp, Finset.sum_image hinj]

/-- **Finite-offset stencil bound for `Δ ≤ 1`** (covering `D = {0}` and Table 2's
`D = {-1, 0, 1}`): if `∀ Δ ∈ D, Δ ≤ 1` and `|c m n k| ≤ 1` (`0 < α`, `0 ≤ p`), then
`shiftBracketConst (mixedWeight α p) c ≤ (∑ Δ ∈ D, α ^ Δ) * 2 ^ p`. -/
theorem shiftBracketConst_finiteOffset_le_of_le_one {α p : ℝ} (hα : 0 < α) (hp : 0 ≤ p)
    {c : ℕ → ℕ → ℕ → ℝ} {D : Finset ℤ}
    (hc_off : ∀ m n k : ℕ, c m n k ≠ 0 → ∃ Δ ∈ D, (k : ℤ) = (m : ℤ) + (n : ℤ) + Δ)
    (hD : ∀ Δ ∈ D, Δ ≤ 1) (hc_abs : ∀ m n k : ℕ, |c m n k| ≤ 1) :
    BddAbove (Set.range fun q : ℕ × ℕ ↦ localBracketRatio (mixedWeight α p) c q.1 q.2) ∧
      shiftBracketConst (mixedWeight α p) c ≤ (∑ Δ ∈ D, α ^ Δ) * (2 : ℝ) ^ p := by
  refine shiftBracketConst_le_of_forall fun m n ↦ ?_
  rw [localBracketRatio_apply, tsum_finiteOffset_eq hc_off m n, Finset.sum_div, Finset.sum_mul]
  refine (Finset.sum_le_sum fun Δ hΔ' ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ D) fun Δ _ _ ↦ by positivity)
  have hΔ : Δ ∈ D := (Finset.mem_filter.mp hΔ').1
  have hnn : 0 ≤ (m : ℤ) + (n : ℤ) + Δ := (Finset.mem_filter.mp hΔ').2
  set k := ((m : ℤ) + (n : ℤ) + Δ).toNat
  have hkZ : (k : ℤ) = (m : ℤ) + (n : ℤ) + Δ := Int.toNat_of_nonneg hnn
  have hkle : (k : ℝ) ≤ (m : ℝ) + (n : ℝ) + 1 := by
    have hZ : (k : ℤ) ≤ (m : ℤ) + (n : ℤ) + 1 := by linarith [hD Δ hΔ]
    exact_mod_cast hZ
  have hαk : α ^ k = α ^ m * α ^ n * α ^ Δ := by
    rw [← zpow_natCast α k, hkZ, zpow_add₀ hα.ne', zpow_add₀ hα.ne', zpow_natCast, zpow_natCast]
  have hpoly : (1 + (k : ℝ)) ^ p ≤
      (2 : ℝ) ^ p * ((1 + (m : ℝ)) ^ p * (1 + (n : ℝ)) ^ p) := by
    have hbase : 1 + (k : ℝ) ≤ 2 * ((1 + (m : ℝ)) * (1 + (n : ℝ))) := by
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [mul_nonneg hm0 hn0]
    calc (1 + (k : ℝ)) ^ p ≤ (2 * ((1 + (m : ℝ)) * (1 + (n : ℝ)))) ^ p :=
          Real.rpow_le_rpow (by positivity) hbase hp
      _ = (2 : ℝ) ^ p * ((1 + (m : ℝ)) ^ p * (1 + (n : ℝ)) ^ p) := by
          rw [Real.mul_rpow (by norm_num) (by positivity),
            Real.mul_rpow (by positivity) (by positivity)]
  rw [mixedWeight_apply, mixedWeight_apply, mixedWeight_apply, hαk, div_le_iff₀ (by positivity)]
  calc |c m n k| * (α ^ m * α ^ n * α ^ Δ * (1 + (k : ℝ)) ^ p)
      ≤ 1 * (α ^ m * α ^ n * α ^ Δ *
          ((2 : ℝ) ^ p * ((1 + (m : ℝ)) ^ p * (1 + (n : ℝ)) ^ p))) :=
        mul_le_mul (hc_abs m n k) (mul_le_mul_of_nonneg_left hpoly (by positivity))
          (by positivity) zero_le_one
    _ = α ^ Δ * (2 : ℝ) ^ p *
          (α ^ m * (1 + (m : ℝ)) ^ p * (α ^ n * (1 + (n : ℝ)) ^ p)) := by ring

/-- Numerical check of Table 2's finite-offset entry (`α = 13 / 10`, `D = {-1, 0, 1}`, `p = 1`):
`(∑ Δ ∈ D, α ^ Δ) * 2 ^ 1 = 399 / 65` and `bchRadius K (399 / 65) = 65 / (1596 * K)`. -/
theorem finiteOffset_table2_exact (K : ℝ) :
    (∑ Δ ∈ ({-1, 0, 1} : Finset ℤ), (13 / 10 : ℝ) ^ Δ) * (2 : ℝ) ^ (1 : ℝ) = 399 / 65 ∧
      bchRadius K (399 / 65) = 65 / (1596 * K) := by
  refine ⟨?_, by rw [bchRadius_apply]; ring⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Int.reduceNeg, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_insert, Real.rpow_one]
  norm_num

/-- **General repaired finite-offset stencil bound** for arbitrary `D : Finset ℤ` (`0 < α`,
`0 ≤ p`, `|c m n k| ≤ 1`):
`shiftBracketConst (mixedWeight α p) c ≤ ∑ Δ ∈ D, α ^ Δ * (1 + Int.toNat Δ) ^ p * 2 ^ p`. -/
theorem shiftBracketConst_finiteOffset_le_general {α p : ℝ} (hα : 0 < α) (hp : 0 ≤ p)
    {c : ℕ → ℕ → ℕ → ℝ} {D : Finset ℤ}
    (hc_off : ∀ m n k : ℕ, c m n k ≠ 0 → ∃ Δ ∈ D, (k : ℤ) = (m : ℤ) + (n : ℤ) + Δ)
    (hc_abs : ∀ m n k : ℕ, |c m n k| ≤ 1) :
    BddAbove (Set.range fun q : ℕ × ℕ ↦ localBracketRatio (mixedWeight α p) c q.1 q.2) ∧
      shiftBracketConst (mixedWeight α p) c ≤
        ∑ Δ ∈ D, α ^ Δ * (1 + (Int.toNat Δ : ℝ)) ^ p * (2 : ℝ) ^ p := by
  refine shiftBracketConst_le_of_forall fun m n ↦ ?_
  rw [localBracketRatio_apply, tsum_finiteOffset_eq hc_off m n, Finset.sum_div]
  refine (Finset.sum_le_sum fun Δ hΔ' ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ D) fun Δ _ _ ↦ by positivity)
  have hnn : 0 ≤ (m : ℤ) + (n : ℤ) + Δ := (Finset.mem_filter.mp hΔ').2
  set k := ((m : ℤ) + (n : ℤ) + Δ).toNat
  have hkZ : (k : ℤ) = (m : ℤ) + (n : ℤ) + Δ := Int.toNat_of_nonneg hnn
  have hkle : (k : ℝ) ≤ (m : ℝ) + (n : ℝ) + (Int.toNat Δ : ℝ) := by
    have hZ : (k : ℤ) ≤ (m : ℤ) + (n : ℤ) + (Int.toNat Δ : ℤ) := by
      have := Int.self_le_toNat Δ; omega
    exact_mod_cast hZ
  have hαk : α ^ k = α ^ m * α ^ n * α ^ Δ := by
    rw [← zpow_natCast α k, hkZ, zpow_add₀ hα.ne', zpow_add₀ hα.ne', zpow_natCast, zpow_natCast]
  have hpoly : (1 + (k : ℝ)) ^ p ≤ (1 + (Int.toNat Δ : ℝ)) ^ p * (2 : ℝ) ^ p *
      ((1 + (m : ℝ)) ^ p * (1 + (n : ℝ)) ^ p) := by
    have hbase : 1 + (k : ℝ) ≤
        (1 + (Int.toNat Δ : ℝ)) * 2 * ((1 + (m : ℝ)) * (1 + (n : ℝ))) := by
      have hd : (0 : ℝ) ≤ (Int.toNat Δ : ℝ) := Nat.cast_nonneg _
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      have hdm : (0 : ℝ) ≤
          (Int.toNat Δ : ℝ) * ((m : ℝ) + (n : ℝ) + (m : ℝ) * (n : ℝ)) := by positivity
      nlinarith [mul_nonneg hm0 hn0]
    calc (1 + (k : ℝ)) ^ p
        ≤ ((1 + (Int.toNat Δ : ℝ)) * 2 * ((1 + (m : ℝ)) * (1 + (n : ℝ)))) ^ p :=
          Real.rpow_le_rpow (by positivity) hbase hp
      _ = (1 + (Int.toNat Δ : ℝ)) ^ p * (2 : ℝ) ^ p *
            ((1 + (m : ℝ)) ^ p * (1 + (n : ℝ)) ^ p) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by norm_num),
            Real.mul_rpow (by positivity) (by positivity)]
  rw [mixedWeight_apply, mixedWeight_apply, mixedWeight_apply, hαk, div_le_iff₀ (by positivity)]
  calc |c m n k| * (α ^ m * α ^ n * α ^ Δ * (1 + (k : ℝ)) ^ p)
      ≤ 1 * (α ^ m * α ^ n * α ^ Δ * ((1 + (Int.toNat Δ : ℝ)) ^ p * (2 : ℝ) ^ p *
          ((1 + (m : ℝ)) ^ p * (1 + (n : ℝ)) ^ p))) :=
        mul_le_mul (hc_abs m n k) (mul_le_mul_of_nonneg_left hpoly (by positivity))
          (by positivity) zero_le_one
    _ = α ^ Δ * (1 + (Int.toNat Δ : ℝ)) ^ p * (2 : ℝ) ^ p *
          (α ^ m * (1 + (m : ℝ)) ^ p * (α ^ n * (1 + (n : ℝ)) ^ p)) := by ring

/-- Counterexample for positive offset `Δ = 3 > 1` (`D = {3}`, `p = 1`, `0 < α`): the Heisenberg
shift bracket `[S^0, S^1] = S^4 = -[S^1, S^0]` defines a special Banach–Malcev Lie algebra on
`ShiftSpace (mixedWeight α 1) (mixedWeight_pos hα 1)` with `localBracketRatio` at `(0, 1)` equal to
`(5 / 2) * α ^ 3 > (∑ Δ ∈ ({3} : Finset ℤ), α ^ Δ) * 2 ^ 1 = 2 * α ^ 3`. -/
theorem exists_finiteOffset_gt_paper_bound {α : ℝ} (hα : 0 < α) :
    ∃ (c : ℕ → ℕ → ℕ → ℝ)
      (hRing : NormedMalcevRing (ShiftSpace (mixedWeight α 1) (mixedWeight_pos hα 1)))
      (hAlg : @NormedMalcevAlgebra ℝ _ (ShiftSpace (mixedWeight α 1) (mixedWeight_pos hα 1)) hRing)
      (hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * mixedWeight α 1 k)
      (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦
        localBracketRatio (mixedWeight α 1) c p.1 p.2)),
      (∀ m n k : ℕ, c m n k = -c n m k) ∧
      (∀ m n k : ℕ, |c m n k| ≤ 1) ∧
      (∀ m n k : ℕ, c m n k ≠ 0 → ∃ Δ ∈ ({3} : Finset ℤ), (k : ℤ) = (m : ℤ) + (n : ℤ) + Δ) ∧
      (∀ x y : ShiftSpace (mixedWeight α 1) (mixedWeight_pos hα 1),
        @Bracket.bracket _ _ hRing.toBracket x y =
          shiftBracket (mixedWeight α 1) (mixedWeight_pos hα 1) c hc_sum hB x y) ∧
      @IsSpecialMalcev ℝ (ShiftSpace (mixedWeight α 1) (mixedWeight_pos hα 1)) _
        hRing.toMalcevRing hAlg.toMalcevAlgebra ∧
      localBracketRatio (mixedWeight α 1) c 0 1 = (5 / 2) * α ^ 3 ∧
      (∑ Δ ∈ ({3} : Finset ℤ), α ^ Δ) * (2 : ℝ) ^ (1 : ℝ) <
        shiftBracketConst (mixedWeight α 1) c := by
  let hw := mixedWeight_pos hα 1
  obtain ⟨hRing, hAlg, hc_sum, hB, hbr, hspec⟩ :=
    heisenberg_special_package hw 0 1 4 (by decide) (by decide) (by decide)
  have hratio : localBracketRatio (mixedWeight α 1) (heisenbergStencil 0 1 4) 0 1 =
      (5 / 2) * α ^ 3 := by
    rw [localBracketRatio_heisenbergStencil _ 0 1 4 (by decide)]
    simp only [and_self, true_or, ↓reduceIte, mixedWeight_apply]
    norm_num [Real.rpow_one]; field_simp [hα.ne']
  refine ⟨heisenbergStencil 0 1 4, hRing, hAlg, hc_sum, hB, ?_, ?_, ?_, hbr, hspec, hratio, ?_⟩
  · intro m n k; simp only [heisenbergStencil]; split_ifs <;> norm_num <;> omega
  · intro m n k; simp only [heisenbergStencil]; split_ifs <;> norm_num
  · intro m n k hne
    refine ⟨3, Finset.mem_singleton_self 3, ?_⟩
    simp only [heisenbergStencil] at hne
    split_ifs at hne with h1 h2
    · rcases h1 with ⟨rfl, rfl, rfl⟩; norm_num
    · rcases h2 with ⟨rfl, rfl, rfl⟩; norm_num
    · exact absurd rfl hne
  · have hle : (5 / 2) * α ^ 3 ≤ shiftBracketConst (mixedWeight α 1) (heisenbergStencil 0 1 4) := by
      rw [shiftBracketConst_def, ← hratio]; exact le_ciSup hB (0, 1)
    have hpaper : (∑ Δ ∈ ({3} : Finset ℤ), α ^ Δ) * (2 : ℝ) ^ (1 : ℝ) = 2 * α ^ 3 := by
      rw [Finset.sum_singleton, Real.rpow_one]; norm_cast; ring
    rw [hpaper]; linarith [pow_pos hα 3]

/-! ### 3. Damped shifts and zero-mode exclusion analysis -/

/-- Damped degree-additive shift stencil restricted to positive degrees `1 ≤ m` and `1 ≤ n`:
`dampedStencil γ ε m n k = if 1 ≤ m ∧ 1 ≤ n ∧ k = m + n then ε m n * γ ^ (m + n) else 0`. -/
@[nolint defsWithUnderscore]
def dampedStencil (γ : ℝ) (ε : ℕ → ℕ → ℝ) (m n k : ℕ) : ℝ :=
  if 1 ≤ m ∧ 1 ≤ n ∧ k = m + n then ε m n * γ ^ (m + n) else 0

/-- Evaluation formula for `dampedStencil`. -/
@[simp, grind =]
theorem dampedStencil_apply (γ : ℝ) (ε : ℕ → ℕ → ℝ) (m n k : ℕ) :
    dampedStencil γ ε m n k =
      if 1 ≤ m ∧ 1 ≤ n ∧ k = m + n then ε m n * γ ^ (m + n) else 0 := by rfl

/-- Local bracket ratio for `dampedStencil` under `expWeight α` (`0 < α`, `0 ≤ γ`). -/
theorem localBracketRatio_dampedStencil {α γ : ℝ} (hα : 0 < α) (hγ0 : 0 ≤ γ)
    (ε : ℕ → ℕ → ℝ) (m n : ℕ) :
    localBracketRatio (expWeight α) (dampedStencil γ ε) m n =
      if 1 ≤ m ∧ 1 ≤ n then |ε m n| * γ ^ (m + n) else 0 := by
  rw [localBracketRatio_apply, tsum_eq_single (m + n)]
  · rw [dampedStencil_apply, expWeight_apply, expWeight_apply, expWeight_apply, pow_add α m n]
    have hden : α ^ m * α ^ n ≠ 0 := (mul_pos (pow_pos hα m) (pow_pos hα n)).ne'
    by_cases hmn : 1 ≤ m ∧ 1 ≤ n
    · simp only [hmn.1, hmn.2, and_self, ↓reduceIte, abs_mul, abs_of_nonneg (pow_nonneg hγ0 _)]
      exact mul_div_cancel_right₀ _ hden
    · simp [hmn]
  · intro k hk
    have hnot : ¬ (1 ≤ m ∧ 1 ≤ n ∧ k = m + n) := fun h ↦ hk h.2.2
    simp [dampedStencil_apply, hnot]

/-- **Damped-shift bracket constant bound**: for `0 < α`, `0 < γ < 1`, and `|ε m n| ≤ 1`,
`shiftBracketConst (expWeight α) (dampedStencil γ ε) ≤ γ ^ 2`. -/
theorem shiftBracketConst_dampedStencil_le {α γ : ℝ} (hα : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {ε : ℕ → ℕ → ℝ} (hε : ∀ m n : ℕ, |ε m n| ≤ 1) :
    BddAbove (Set.range fun p : ℕ × ℕ ↦
      localBracketRatio (expWeight α) (dampedStencil γ ε) p.1 p.2) ∧
      shiftBracketConst (expWeight α) (dampedStencil γ ε) ≤ γ ^ 2 := by
  refine shiftBracketConst_le_of_forall fun m n ↦ ?_
  rw [localBracketRatio_dampedStencil hα hγ0.le]
  split_ifs with hmn
  · calc |ε m n| * γ ^ (m + n)
        ≤ 1 * γ ^ 2 := mul_le_mul (hε m n) (pow_le_pow_of_le_one hγ0.le hγ1.le (by omega))
          (pow_nonneg hγ0.le _) zero_le_one
      _ = γ ^ 2 := one_mul _
  · positivity

/-- **Damped-shift BCH radius lower bound** (`main.tex:540`): for `0 < α`, `0 < γ < 1`, `0 < K`,
`|ε m n| ≤ 1`, and positive bracket constant `0 < shiftBracketConst`, we have
`1 / (4 * K * γ ^ 2) ≤ bchRadius K (shiftBracketConst (expWeight α) (dampedStencil γ ε))`. -/
theorem bchRadius_dampedStencil_ge {α γ K : ℝ} (hα : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hK : 0 < K) {ε : ℕ → ℕ → ℝ} (hε : ∀ m n : ℕ, |ε m n| ≤ 1)
    (hBpos : 0 < shiftBracketConst (expWeight α) (dampedStencil γ ε)) :
    1 / (4 * K * γ ^ 2) ≤
      bchRadius K (shiftBracketConst (expWeight α) (dampedStencil γ ε)) := by
  have hle := (shiftBracketConst_dampedStencil_le hα hγ0 hγ1 hε).2
  have hle_bch := bchRadius_le_bchRadius hK hBpos hle
  rwa [bchRadius_apply] at hle_bch

/-- **Skew-symmetric damped-shift refinement** (refutes the equality `B = γ ^ 2` at
`main.tex:685`): under standing skew-symmetry (`ε m n = -ε n m`), the diagonal entry `(1, 1)`
vanishes (`ε 1 1 = 0`), so every surviving pair `m, n ≥ 1` satisfies `m + n ≥ 3`, forcing
`shiftBracketConst (expWeight α) (dampedStencil γ ε) ≤ γ ^ 3 < γ ^ 2`. -/
theorem shiftBracketConst_dampedStencil_le_cube_of_skew {α γ : ℝ} (hα : 0 < α)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {ε : ℕ → ℕ → ℝ}
    (hskew : ∀ m n : ℕ, ε m n = -ε n m) (hε : ∀ m n : ℕ, |ε m n| ≤ 1) :
    BddAbove (Set.range fun p : ℕ × ℕ ↦
      localBracketRatio (expWeight α) (dampedStencil γ ε) p.1 p.2) ∧
      shiftBracketConst (expWeight α) (dampedStencil γ ε) ≤ γ ^ 3 ∧
      shiftBracketConst (expWeight α) (dampedStencil γ ε) < γ ^ 2 := by
  have hbound : BddAbove (Set.range fun p : ℕ × ℕ ↦
      localBracketRatio (expWeight α) (dampedStencil γ ε) p.1 p.2) ∧
      shiftBracketConst (expWeight α) (dampedStencil γ ε) ≤ γ ^ 3 := by
    refine shiftBracketConst_le_of_forall fun m n ↦ ?_
    rw [localBracketRatio_dampedStencil hα hγ0.le]
    split_ifs with hmn
    · by_cases heq : m = n
      · subst heq
        have hzero : ε m m = 0 := by linarith [hskew m m]
        rw [hzero, abs_zero, zero_mul]; positivity
      · calc |ε m n| * γ ^ (m + n)
            ≤ 1 * γ ^ 3 := mul_le_mul (hε m n)
                (pow_le_pow_of_le_one hγ0.le hγ1.le (by omega))
                (pow_nonneg hγ0.le _) zero_le_one
          _ = γ ^ 3 := one_mul _
    · positivity
  have hlt : γ ^ 3 < γ ^ 2 := by nlinarith [sq_pos_of_pos hγ0]
  exact ⟨hbound.1, hbound.2, lt_of_le_of_lt hbound.2 hlt⟩

/-- Sharp skew-symmetric attainment `shiftBracketConst (expWeight α) (dampedStencil γ ε) = γ ^ 3`
when `|ε 1 2| = 1`, yielding `bchRadius K B = 1 / (4 * K * γ ^ 3) > 1 / (4 * K * γ ^ 2)`. -/
theorem shiftBracketConst_dampedStencil_eq_cube {α γ K : ℝ} (hα : 0 < α) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hK : 0 < K) {ε : ℕ → ℕ → ℝ} (hskew : ∀ m n : ℕ, ε m n = -ε n m)
    (hε : ∀ m n : ℕ, |ε m n| ≤ 1) (h12 : |ε 1 2| = 1) :
    shiftBracketConst (expWeight α) (dampedStencil γ ε) = γ ^ 3 ∧
      bchRadius K (shiftBracketConst (expWeight α) (dampedStencil γ ε)) =
        1 / (4 * K * γ ^ 3) ∧
      1 / (4 * K * γ ^ 2) <
        bchRadius K (shiftBracketConst (expWeight α) (dampedStencil γ ε)) := by
  obtain ⟨hbdd, hle, _⟩ := shiftBracketConst_dampedStencil_le_cube_of_skew hα hγ0 hγ1 hskew hε
  have heq : shiftBracketConst (expWeight α) (dampedStencil γ ε) = γ ^ 3 := by
    refine le_antisymm hle ?_
    rw [shiftBracketConst_def]
    have hval : localBracketRatio (expWeight α) (dampedStencil γ ε) 1 2 = γ ^ 3 := by
      rw [localBracketRatio_dampedStencil hα hγ0.le]; simp [h12]
    exact hval ▸ le_ciSup hbdd (1, 2)
  have hrad : bchRadius K (shiftBracketConst (expWeight α) (dampedStencil γ ε)) =
      1 / (4 * K * γ ^ 3) := by rw [heq, bchRadius_apply]
  have hlt : 1 / (4 * K * γ ^ 2) < 1 / (4 * K * γ ^ 3) := by
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    have : γ ^ 3 < γ ^ 2 := by nlinarith [sq_pos_of_pos hγ0]
    nlinarith
  exact ⟨heq, hrad, hrad.symm ▸ hlt⟩

/-- **Special Banach–Malcev damped-shift witness** (attaining the sharp skew-symmetric bound
`B = γ ^ 3 < γ ^ 2`): the damped Heisenberg bracket `[S^1, S^2] = γ ^ 3 S^3` on
`ShiftSpace (expWeight α) (expWeight_pos hα)` (`0 < α`, `0 < γ < 1`) is a complete special
Banach–Malcev algebra with `shiftBracketConst = γ ^ 3 < γ ^ 2` and
`bchRadius K B = 1 / (4 * K * γ ^ 3) > 1 / (4 * K * γ ^ 2)`. -/
theorem exists_special_dampedShift_eq_cube {α γ K : ℝ} (hα : 0 < α) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hK : 0 < K) :
    ∃ (ε : ℕ → ℕ → ℝ) (hRing : NormedMalcevRing (ShiftSpace (expWeight α) (expWeight_pos hα)))
      (hAlg : @NormedMalcevAlgebra ℝ _ (ShiftSpace (expWeight α) (expWeight_pos hα)) hRing)
      (hc_sum : ∀ m n : ℕ,
        Summable fun k : ℕ ↦ |dampedStencil γ ε m n k| * expWeight α k)
      (hB : BddAbove (Set.range fun p : ℕ × ℕ ↦
        localBracketRatio (expWeight α) (dampedStencil γ ε) p.1 p.2)),
      (∀ m n : ℕ, ε m n = -ε n m) ∧ (∀ m n : ℕ, |ε m n| ≤ 1) ∧
      (∀ x y : ShiftSpace (expWeight α) (expWeight_pos hα),
        @Bracket.bracket _ _ hRing.toBracket x y =
          shiftBracket (expWeight α) (expWeight_pos hα) (dampedStencil γ ε) hc_sum hB x y) ∧
      @IsSpecialMalcev ℝ (ShiftSpace (expWeight α) (expWeight_pos hα)) _
        hRing.toMalcevRing hAlg.toMalcevAlgebra ∧
      shiftBracketConst (expWeight α) (dampedStencil γ ε) = γ ^ 3 ∧
      shiftBracketConst (expWeight α) (dampedStencil γ ε) < γ ^ 2 ∧
      1 / (4 * K * γ ^ 2) <
        bchRadius K (shiftBracketConst (expWeight α) (dampedStencil γ ε)) := by
  let ε : ℕ → ℕ → ℝ := fun m n ↦
    if m = 1 ∧ n = 2 then 1 else if m = 2 ∧ n = 1 then -1 else 0
  have hskew : ∀ m n : ℕ, ε m n = -ε n m := fun m n ↦ by
    simp only [ε]; split_ifs <;> norm_num <;> omega
  have hε : ∀ m n : ℕ, |ε m n| ≤ 1 := fun m n ↦ by
    simp only [ε]; split_ifs <;> norm_num
  have h12 : |ε 1 2| = 1 := by simp [ε]
  let c := dampedStencil γ ε
  have hc_eq : ∀ m n k : ℕ, c m n k =
      if m = 1 ∧ n = 2 ∧ k = 3 then γ ^ 3
      else if m = 2 ∧ n = 1 ∧ k = 3 then -(γ ^ 3) else 0 := fun m n k ↦ by
    by_cases h1 : m = 1 ∧ n = 2 ∧ k = 3
    · rcases h1 with ⟨rfl, rfl, rfl⟩; simp [c, ε]
    · by_cases h2 : m = 2 ∧ n = 1 ∧ k = 3
      · rcases h2 with ⟨rfl, rfl, rfl⟩; simp [c, ε]
      · simp only [c, dampedStencil_apply, ε, h1, h2, ↓reduceIte]
        split_ifs <;> (first | omega | simp)
  have hc_skew : ∀ m n k : ℕ, c m n k = -c n m k := fun m n k ↦ by
    by_cases h1 : m = 1 ∧ n = 2 ∧ k = 3
    · rcases h1 with ⟨rfl, rfl, rfl⟩; simp [hc_eq]
    · by_cases h2 : m = 2 ∧ n = 1 ∧ k = 3
      · rcases h2 with ⟨rfl, rfl, rfl⟩; simp [hc_eq]
      · have h1' : ¬ (n = 1 ∧ m = 2 ∧ k = 3) := fun h ↦ h2 ⟨h.2.1, h.1, h.2.2⟩
        have h2' : ¬ (n = 2 ∧ m = 1 ∧ k = 3) := fun h ↦ h1 ⟨h.2.1, h.1, h.2.2⟩
        simp [hc_eq, h1, h2, h1', h2']
  have hc_sum : ∀ m n : ℕ, Summable fun k : ℕ ↦ |c m n k| * expWeight α k := fun m n ↦
    summable_of_ne_finset_zero (s := {3}) fun k hk ↦ by
      have hne : k ≠ 3 := Finset.notMem_singleton.mp hk
      rw [hc_eq]; split_ifs <;> simp <;> omega
  obtain ⟨hB, _, hlt_sq⟩ := shiftBracketConst_dampedStencil_le_cube_of_skew hα hγ0 hγ1 hskew hε
  obtain ⟨heq_cube, _, hrad_lt⟩ :=
    shiftBracketConst_dampedStencil_eq_cube hα hγ0 hγ1 hK hskew hε h12
  let hw := expWeight_pos hα
  have hbr_apply : ∀ (x y : ShiftSpace (expWeight α) hw) (k : ℕ),
      shiftBracket (expWeight α) hw c hc_sum hB x y k =
        if k = 3 then γ ^ 3 * (x 1 * y 2 - x 2 * y 1) else 0 := fun x y k ↦ by
    rw [shiftBracket_apply]
    by_cases hk : k = 3
    · subst hk; simp only [↓reduceIte]
      have hsupp : ∀ p ∉ ({(1, 2), (2, 1)} : Finset (ℕ × ℕ)),
          x p.1 * y p.2 * c p.1 p.2 3 = 0 := by
        rintro ⟨m, n⟩ hp
        have h1 : ¬ (m = 1 ∧ n = 2) := fun h ↦ hp (by simp [h.1, h.2])
        have h2 : ¬ (m = 2 ∧ n = 1) := fun h ↦ hp (by simp [h.1, h.2])
        rw [hc_eq]; split_ifs <;> simp <;> omega
      rw [tsum_eq_sum hsupp, Finset.sum_pair (by decide)]
      rw [hc_eq, hc_eq]; simp; ring
    · simp only [hk, ↓reduceIte]
      have hzero : (fun p : ℕ × ℕ ↦ x p.1 * y p.2 * c p.1 p.2 k) = 0 := by
        ext ⟨m, n⟩; simp only [Pi.zero_apply, hc_eq]; split_ifs <;> simp <;> omega
      rw [hzero]; exact tsum_zero
  have h2 : ∀ a b d : ShiftSpace (expWeight α) hw,
      shiftBracket (expWeight α) hw c hc_sum hB
        (shiftBracket (expWeight α) hw c hc_sum hB a b) d = 0 := fun a b d ↦ by
    ext k; rw [hbr_apply, hbr_apply _ _ 1, hbr_apply _ _ 2, SequenceSpace.WeightedLp.zero_apply]
    simp
  have hspan : ∀ x y z : ShiftSpace (expWeight α) hw,
      x ∈ Submodule.span ℝ (Set.range (shiftGen (expWeight α) hw)) →
      y ∈ Submodule.span ℝ (Set.range (shiftGen (expWeight α) hw)) →
      z ∈ Submodule.span ℝ (Set.range (shiftGen (expWeight α) hw)) →
      shiftMalcevJacobian (expWeight α) hw c hc_sum hB x y
          (shiftBracket (expWeight α) hw c hc_sum hB x z) =
        shiftBracket (expWeight α) hw c hc_sum hB
          (shiftMalcevJacobian (expWeight α) hw c hc_sum hB x y z) x := fun x y z _ _ _ ↦ by
    simp only [shiftMalcevJacobian_apply, h2, add_zero]
    ext k; simp [shiftBracket_apply]
  let hRing := shiftNormedMalcevRingOfSpan (expWeight α) hw c hc_skew hc_sum hB hspan
  let hAlg := shiftNormedMalcevAlgebraOfSpan (expWeight α) hw c hc_skew hc_sum hB hspan
  have hspec : @IsSpecialMalcev ℝ (ShiftSpace (expWeight α) hw) _ hRing.toMalcevRing
      (@NormedMalcevAlgebra.toMalcevAlgebra ℝ _ (ShiftSpace (expWeight α) hw) hRing hAlg) := by
    let _ := hRing
    let _ := hAlg
    have hadd : ∀ a b : ShiftSpace (expWeight α) hw, ∀ n, (a + b) n = a n + b n := fun _ _ _ ↦ rfl
    have hsmul : ∀ (r : ℝ) (a : ShiftSpace (expWeight α) hw) (n : ℕ),
        (r • a) n = r * a n := fun _ _ _ ↦ rfl
    have hlie : ∀ (x y : ShiftSpace (expWeight α) hw) (k : ℕ),
        (⁅x, y⁆ : ShiftSpace (expWeight α) hw) k =
          if k = 3 then γ ^ 3 * (x 1 * y 2 - x 2 * y 1) else 0 := hbr_apply
    let mat : ShiftSpace (expWeight α) hw → Matrix (Fin 3) (Fin 3) ℝ :=
      fun x ↦ !![0, γ ^ 3 * x 1, x 3; 0, 0, x 2; 0, 0, 0]
    let tail : ShiftSpace (expWeight α) hw → (ℕ → ℝ) :=
      fun x n ↦ if n = 1 ∨ n = 2 ∨ n = 3 then 0 else x n
    let ι : MalcevHom ℝ (ShiftSpace (expWeight α) hw)
        (AltMalcev (Matrix (Fin 3) (Fin 3) ℝ × (ℕ → ℝ))) :=
      { toFun := fun x ↦ AltMalcev.of (mat x, tail x)
        map_add' := fun x y ↦ by
          rw [← AltMalcev.of_add]; apply congrArg AltMalcev.of
          refine Prod.ext ?_ ?_
          · ext r s; fin_cases r <;> fin_cases s <;> simp [mat, hadd]; ring
          · ext n; by_cases hn : n = 1 ∨ n = 2 ∨ n = 3 <;> simp [tail, hn, hadd]
        map_smul' := fun r x ↦ by
          rw [← AltMalcev.of_smul]; apply congrArg AltMalcev.of
          refine Prod.ext ?_ ?_
          · ext p q; fin_cases p <;> fin_cases q <;> simp [mat, hsmul]; ring
          · ext n; by_cases hn : n = 1 ∨ n = 2 ∨ n = 3 <;> simp [tail, hn, hsmul]
        map_lie' := fun x y ↦ by
          rw [AltMalcev.lie_def, AltMalcev.toRing_of, AltMalcev.toRing_of]
          apply congrArg AltMalcev.of
          refine Prod.ext ?_ ?_
          · ext r s; fin_cases r <;> fin_cases s <;> simp [mat, hlie]; ring
          · ext n
            change tail ⁅x, y⁆ n = tail x n * tail y n - tail y n * tail x n
            rw [mul_comm (tail y n) (tail x n), sub_self]
            simp only [tail, hlie]; split_ifs <;> (first | rfl | omega) }
    refine IsSpecialMalcev.of_altMalcevEmbedding ι fun x y hxy ↦ ?_
    have hpair := congrArg AltMalcev.toRing hxy
    have hmat : mat x = mat y := congrArg Prod.fst hpair
    have htail : tail x = tail y := congrArg Prod.snd hpair
    ext n
    by_cases hn1 : n = 1
    · subst hn1
      have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 1) hmat
      simp only [mat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01
      exact mul_left_cancel₀ (pow_ne_zero 3 hγ0.ne') h01
    · by_cases hn2 : n = 2
      · subst hn2
        have h12' := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 2) hmat
        simpa [mat] using h12'
      · by_cases hn3 : n = 3
        · subst hn3
          have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 2) hmat
          simpa [mat] using h02
        · have ht := congrFun htail n
          simpa [tail, hn1, hn2, hn3] using ht
  exact ⟨ε, hRing, hAlg, hc_sum, hB, hskew, hε, fun _ _ ↦ rfl, hspec,
    heq_cube, hlt_sq, hrad_lt⟩

/-- **Remarks 4.2–4.3 (zero-mode inclusion)**: if the `m, n ≥ 1` restriction is omitted
(`stdStencil (fun m n ↦ ε m n * γ ^ (m + n))` with `|ε 0 1| = 1`), `localBracketRatio` at `(0, 1)`
equals `γ > γ ^ 2`; and under `expWeight γ` with `stdStencil semidirectEps`,
`shiftBracketConst (expWeight γ) (stdStencil semidirectEps) = 1 > γ ^ 2`. -/
theorem dampedStencil_zeroMode_remarks {α γ : ℝ} (hα : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {ε : ℕ → ℕ → ℝ} (h01 : |ε 0 1| = 1) :
    localBracketRatio (expWeight α) (stdStencil fun m n ↦ ε m n * γ ^ (m + n)) 0 1 = γ ∧
      γ ^ 2 < γ ∧
      shiftBracketConst (expWeight γ) (stdStencil semidirectEps) = 1 ∧
      γ ^ 2 < 1 := by
  refine ⟨?_, by nlinarith, shiftBracketConst_expWeight_semidirectEps hγ0, by nlinarith⟩
  rw [localBracketRatio_expWeight_stdStencil hα, zero_add, pow_one, abs_mul, h01, one_mul,
    abs_of_pos hγ0]

end Papers.arxiv_2511_06357

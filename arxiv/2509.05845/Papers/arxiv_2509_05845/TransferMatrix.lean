module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rogelio N. Lopez-Bonilla, Julian Allagan,
   Shawn M. Langley, Angel J. Clinton, "Golden Ratio Growth and Phase Transitions in Chromatic
   Counts of Circular Chord Graphs", arXiv:2509.05845, https://arxiv.org/abs/2509.05845.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Algebra.LinearRecurrence.Basic
public import PaperLib.Algebra.LinearRecurrence.SkolemMahlerLech
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2509_05845.Defs
import PaperLib.Algebra.LinearRecurrence.Closure
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Transfer Matrix Trace Formulas, Linear Recurrences, and Spectral Bounds

Window state-space cardinalities, single-window and paired-window walk-trace identities for
generalized circular chord graphs $\mathcal{C}_n^{(k)}$, Cayley–Hamilton trace recurrences, the
Skolem–Mahler–Lech zero-set theorem, unconditional C-finiteness of $r \mapsto
P(\mathcal{C}_{r+2k}^{(k)}, q)$, row-sum exponential upper bounds for even $n$ at $(k, q) = (3, 3)$,
and genuine-carrier counterexamples to single-matrix power-trace representations across parities.

## Main declarations

- **Window cardinalities**:
  `Papers.arxiv_2509_05845.card_legalWindow`,
  `Papers.arxiv_2509_05845.card_legalWindow_three`,
  `Papers.arxiv_2509_05845.card_pairedWindow_three`,
  `Papers.arxiv_2509_05845.card_pairedWindow_three_three`,
  `Papers.arxiv_2509_05845.card_pairedWindow_three_three_le`.
- **Single-window and paired-window trace formulas**:
  `Papers.arxiv_2509_05845.localChromaticCount_eq_trace`,
  `Papers.arxiv_2509_05845.chromaticCount_eq_trace_of_odd`,
  `Papers.arxiv_2509_05845.chromaticCount_two_mul_eq_trace`,
  `Papers.arxiv_2509_05845.trace_pairedSwap_mul_pow_odd`,
  `Papers.arxiv_2509_05845.chromaticCount_two_mul_eq_trace_of_odd`.
- **Cayley–Hamilton, trace recurrences, Skolem–Mahler–Lech, and unconditional C-finiteness**:
  `Papers.arxiv_2509_05845.cayley_hamilton`,
  `Papers.arxiv_2509_05845.isSolution_ofMonic_charpoly_trace_mul_pow`,
  `Papers.arxiv_2509_05845.isSolution_ofMonic_charpoly_trace_pow`,
  `Papers.arxiv_2509_05845.isCFinite_trace_mul_pow`,
  `Papers.arxiv_2509_05845.isCFinite_trace_pow`,
  `Papers.arxiv_2509_05845.skolem_mahler_lech`,
  `Papers.arxiv_2509_05845.isCFinite_chromaticCount_shift`,
  `Papers.arxiv_2509_05845.isCFinite_threeColorCount_add_six`.
- **Even-$n$ row-sum upper bounds and trace counterexamples**:
  `Papers.arxiv_2509_05845.row_sum_pairedShiftMatrix_three_le`,
  `Papers.arxiv_2509_05845.row_sum_pairedShiftMatrix_three_pow_three_le`,
  `Papers.arxiv_2509_05845.trace_pairedSwap_mul_pairedShift_three_pow_le`,
  `Papers.arxiv_2509_05845.abs_trace_pairedSwap_mul_pairedShift_three_pow_le`,
  `Papers.arxiv_2509_05845.threeColorCount_two_mul_le`,
  `Papers.arxiv_2509_05845.trace_pairedShiftMatrix_three_pow_three`,
  `Papers.arxiv_2509_05845.trace_pairedShiftMatrix_three_pow_four`,
  `Papers.arxiv_2509_05845.trace_pairedSwap_mul_pairedShift_three_pow_four`,
  `Papers.arxiv_2509_05845.not_exists_matrix_trace_pow_eq_chromaticCount_three_two`.

## Source correspondence

Corresponds to `arXiv:2509.05845v1`:
- Section 3 (Theorem 3.1, Remark 3.1 at lines 133–135, Theorems 3.2–3.3 and 3.5, lines 125–146,
  210–231).
- Section 4 (Eq. (1), lines 290–296).

## Formalization Notes

1. In Theorem 3.1 (lines 125–131), the single-window trace identity
   $P(\mathcal{C}_n^{(k)}, q) = \mathrm{tr}(A_{k,q}^n)$ holds for diameter-free graphs and hence for
   all odd $n > k$ (`localChromaticCount_eq_trace`, `chromaticCount_eq_trace_of_odd`). Across both
   parities, diameter edges at even $n$ obstruct representing $P(\mathcal{C}_n^{(k)}, q)$ as
   $\mathrm{tr}(A^n)$ for a single fixed matrix $A$, witnessed at $(k, q) = (3, 2)$ by
   `not_exists_matrix_trace_pow_eq_chromaticCount_three_two`. Combining
   `chromaticCount_eq_trace_of_odd` with `chromaticCount_two_mul_eq_trace` nevertheless establishes
   the linear-recurrence conclusion unconditionally for $r \mapsto P(\mathcal{C}_{r+2k}^{(k)}, q)$
   (`isCFinite_chromaticCount_shift`).
2. In Theorem 3.5 (lines 210–231), shifting a paired window $m$ steps around a
   $2m$-cycle swaps the two opposite windows, so $P(\mathcal{C}_{2m}^{(k)}, q) = \mathrm{tr}(J M^m)$
   (`chromaticCount_two_mul_eq_trace`). When $m$ is odd, $\mathrm{tr}(J M^m) = \mathrm{tr}((JM)^m)$
   (`chromaticCount_two_mul_eq_trace_of_odd`), whereas at $(k, q) = (3, 3)$ one has
   $\mathrm{tr}(M^3) = 0 \ne P(\mathcal{C}_6^{(3)}, 3)$ (`trace_pairedShiftMatrix_three_pow_three`)
   and $\mathrm{tr}(M^4) = \mathrm{tr}((JM)^4) = 114 \ne 0 = P(\mathcal{C}_8^{(3)}, 3)$
   (`trace_pairedShiftMatrix_three_pow_four`, `trace_pairedSwap_mul_pairedShift_three_pow_four`).
-/

public section

namespace Papers.arxiv_2509_05845

open SimpleGraph Polynomial

/-! ### Window State-Space Cardinalities -/

section WindowCard

private lemma fin_snoc_eq_dite {n : ℕ} {α : Type*} (f : Fin n → α) (b : α) (j : Fin (n + 1)) :
    Fin.snoc (α := fun _ ↦ α) f b j = if h : j.val < n then f ⟨j.val, h⟩ else b := by
  split_ifs with hj
  · exact Fin.snoc_castSucc (α := fun _ ↦ α) b f ⟨j.val, hj⟩
  · rw [show j = Fin.last n from Fin.ext (by simp; omega), Fin.snoc_last]

private def legalWindowInit {m q : ℕ} (w : LegalWindow (m + 2) q) : LegalWindow (m + 1) q :=
  ⟨fun i ↦ w i.castSucc, fun i hi ↦
    w.adj_ne i.castSucc (by rw [Fin.val_castSucc]; exact Nat.lt_succ_of_lt hi)⟩

private def legalWindowSnoc {m q : ℕ} (w : LegalWindow (m + 1) q) (c : Fin q)
    (hc : c ≠ w (Fin.last m)) : LegalWindow (m + 2) q :=
  ⟨Fin.snoc (α := fun _ ↦ Fin q) w c, fun i hi ↦ by
    rw [fin_snoc_eq_dite, fin_snoc_eq_dite]
    have hval : (⟨i.val + 1, hi⟩ : Fin (m + 2)).val = i.val + 1 := rfl
    split_ifs with h1 h2 h2
    · exact w.adj_ne ⟨i.val, h2⟩ (by rw [hval] at h1; exact h1)
    · exfalso; rw [hval] at h1; omega
    · rw [show (⟨i.val, h2⟩ : Fin (m + 1)) = Fin.last m from
        Fin.ext (by simp; rw [hval] at h1; omega)]; exact hc
    · exfalso; omega⟩

/-- For `k ≥ 1`, there are `q * (q - 1) ^ (k - 1)` legal windows of length `k` over `Fin q`. -/
theorem card_legalWindow {k : ℕ} (hk : 1 ≤ k) (q : ℕ) :
    Fintype.card (LegalWindow k q) = q * (q - 1) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩; clear hk
  induction m with
  | zero =>
    have heq : LegalWindow 1 q ≃ Fin q :=
      ⟨fun w ↦ w 0, fun c ↦ ⟨fun _ ↦ c, fun _ hi ↦ by omega⟩,
        fun w ↦ by ext i; fin_cases i; rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr heq, Fintype.card_fin]; simp
  | succ m ih =>
    let F := fun w : LegalWindow (m + 1) q ↦ {c : Fin q // c ≠ w (Fin.last m)}
    let toS : LegalWindow (m + 2) q → Σ w, F w := fun w ↦
      ⟨legalWindowInit w, ⟨w (Fin.last (m + 1)),
        w.adj_ne ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩ (Nat.lt_succ_self (m + 1))⟩⟩
    let fromS : (Σ w, F w) → LegalWindow (m + 2) q := fun ⟨w, c⟩ ↦ legalWindowSnoc w c.1 c.2
    have hlinv : Function.LeftInverse fromS toS := fun w ↦ by
      ext i; exact Fin.lastCases (by simp [fromS, toS, legalWindowSnoc])
        (fun j ↦ by simp [fromS, toS, legalWindowSnoc, legalWindowInit]) i
    have hrinv : Function.RightInverse fromS toS := fun ⟨w, c⟩ ↦ by
      have hw : (toS (fromS ⟨w, c⟩)).1 = w := by
        ext i; simp [fromS, toS, legalWindowInit, legalWindowSnoc]
      refine Sigma.ext hw (heq_of_eqRec_eq (congrArg F hw) (Subtype.ext ?_))
      have hc : ∀ (u v : LegalWindow (m + 1) q) (hu : u = v) (x : F u),
          (congrArg F hu ▸ x).1 = x.1 := by rintro u _ rfl x; rfl
      rw [hc _ _ hw]; simp [fromS, toS, legalWindowSnoc]
    have hfiber : ∀ w : LegalWindow (m + 1) q, Fintype.card (F w) = q - 1 := fun w ↦ by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp
    rw [Fintype.card_congr ⟨toS, fromS, hlinv, hrinv⟩, Fintype.card_sigma]
    simp_rw [hfiber]; rw [Finset.sum_const, Finset.card_univ, ih, smul_eq_mul]
    simp [pow_succ, mul_assoc]

/-- For `k ≥ 1`, there are `3 * 2 ^ (k - 1)` legal windows of length `k` over `3` colors. -/
theorem card_legalWindow_three {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (LegalWindow k 3) = 3 * 2 ^ (k - 1) := by
  simpa using card_legalWindow hk 3

/-- For `k ≥ 1`, there are `6 * 3 ^ (k - 1)` compatible paired windows of length `k` over `3`
colors. -/
theorem card_pairedWindow_three {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (PairedWindow k 3) = 6 * 3 ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩; clear hk
  induction m with
  | zero =>
    have heq : PairedWindow 1 3 ≃ {ab : Fin 3 × Fin 3 // ab.1 ≠ ab.2} :=
      ⟨fun p ↦ ⟨(p.fst 0, p.snd 0), p.compat 0⟩,
        fun ab ↦ ⟨⟨fun _ ↦ ab.1.1, fun _ hi ↦ by omega⟩, ⟨fun _ ↦ ab.1.2, fun _ hi ↦ by omega⟩,
          fun j ↦ by fin_cases j; exact ab.2⟩,
        fun p ↦ by ext i <;> (fin_cases i; rfl), fun _ ↦ rfl⟩
    rw [Fintype.card_congr heq]; decide
  | succ m ih =>
    let PType := fun p : PairedWindow (m + 1) 3 ↦
      {ab : Fin 3 × Fin 3 // ab.1 ≠ p.fst (Fin.last m) ∧ ab.2 ≠ p.snd (Fin.last m) ∧ ab.1 ≠ ab.2}
    let toS : PairedWindow (m + 2) 3 → Σ p, PType p := fun p ↦
      ⟨⟨legalWindowInit p.fst, legalWindowInit p.snd, fun j ↦ p.compat j.castSucc⟩,
        ⟨(p.fst (Fin.last (m + 1)), p.snd (Fin.last (m + 1))),
          p.fst.adj_ne ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩ (Nat.lt_succ_self (m + 1)),
          p.snd.adj_ne ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩ (Nat.lt_succ_self (m + 1)),
          p.compat (Fin.last (m + 1))⟩⟩
    let fromS : (Σ p, PType p) → PairedWindow (m + 2) 3 := fun ⟨p, ab⟩ ↦
      ⟨legalWindowSnoc p.fst ab.1.1 ab.2.1, legalWindowSnoc p.snd ab.1.2 ab.2.2.1, fun j ↦
        Fin.lastCases (by simpa [legalWindowSnoc] using ab.2.2.2)
          (fun j' ↦ by simp [legalWindowSnoc, p.compat j']) j⟩
    have hlinv : Function.LeftInverse fromS toS := fun p ↦ by
      ext i <;> exact Fin.lastCases (by simp [fromS, toS, legalWindowSnoc])
        (fun j ↦ by simp [fromS, toS, legalWindowSnoc, legalWindowInit]) i
    have hrinv : Function.RightInverse fromS toS := fun ⟨p, ab⟩ ↦ by
      have hp : (toS (fromS ⟨p, ab⟩)).1 = p := by
        ext i <;> simp [fromS, toS, legalWindowInit, legalWindowSnoc]
      refine Sigma.ext hp (heq_of_eqRec_eq (congrArg PType hp) (Subtype.ext ?_))
      have hc : ∀ (u v : PairedWindow (m + 1) 3) (hu : u = v) (x : PType u),
          (congrArg PType hu ▸ x).1 = x.1 := by rintro u _ rfl x; rfl
      rw [hc _ _ hp]; simp [fromS, toS, legalWindowSnoc]
    have hfiber : ∀ x y : Fin 3, x ≠ y →
        Fintype.card {ab : Fin 3 × Fin 3 // ab.1 ≠ x ∧ ab.2 ≠ y ∧ ab.1 ≠ ab.2} = 3 := by
      intro x y hxy; fin_cases x <;> fin_cases y <;> first | exact absurd rfl hxy | decide
    rw [Fintype.card_congr ⟨toS, fromS, hlinv, hrinv⟩, Fintype.card_sigma]
    simp_rw [show ∀ p : PairedWindow (m + 1) 3, Fintype.card (PType p) = 3 from
      fun p ↦ hfiber _ _ (p.compat (Fin.last m))]
    rw [Finset.sum_const, Finset.card_univ, ih, smul_eq_mul]; simp [pow_succ, mul_assoc]

/-- For `k = 3` and `q = 3`, there are exactly `54` compatible paired windows. -/
theorem card_pairedWindow_three_three : Fintype.card (PairedWindow 3 3) = 54 := by
  simpa using card_pairedWindow_three (k := 3) (by omega)

/-- The paired-window state space for `k = 3` and `q = 3` has size at most `144`. -/
theorem card_pairedWindow_three_three_le : Fintype.card (PairedWindow 3 3) ≤ 144 := by
  rw [card_pairedWindow_three_three]; omega

end WindowCard

/-! ### Single-Window and Paired-Window Walk-Trace Theorems -/

section WalkTrace

private lemma natCast_zmod_ne_zero {n a : ℕ} (ha : 0 < a) (han : a < n) : (a : ZMod n) ≠ 0 :=
  (ZMod.natCast_eq_zero_iff a n).not.mpr (Nat.not_dvd_of_pos_of_lt ha han)

private lemma zmod_ne_add {n : ℕ} (v : ZMod n) {a : ZMod n} (ha : a ≠ 0) : v ≠ v + a :=
  fun h ↦ ha (add_left_cancel (a := v) (by rw [add_zero]; exact h.symm))

private lemma zmod_add_natCast_val {n : ℕ} [NeZero n] (u : ZMod n) (a : ℕ) :
    (u + (a : ZMod n)).val = (u.val + a) % n := by
  calc (u + (a : ZMod n)).val = (((u.val + a : ℕ) : ZMod n)).val := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
    _ = (u.val + a) % n := ZMod.val_natCast n (u.val + a)

private abbrev StepWalk {α : Type*} (P : α → α → Prop) (m : ℕ) (a b : α) : Type _ :=
  {f : Fin (m + 1) → α // f 0 = a ∧ f (Fin.last m) = b ∧ ∀ i : Fin m, P (f i.castSucc) (f i.succ)}

private lemma matrix_pow_boole_apply_eq_card_stepWalk {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → α → Prop) [DecidableRel P] (m : ℕ) (a b : α) :
    ((Matrix.of fun x y : α ↦ if P x y then (1 : ℤ) else 0) ^ m) a b =
      (Fintype.card (StepWalk P m a b) : ℤ) := by
  classical
  let M : Matrix α α ℤ := Matrix.of fun x y ↦ if P x y then 1 else 0
  induction m generalizing b with
  | zero =>
    have heq : StepWalk P 0 a b ≃ PLift (a = b) :=
      ⟨fun f ↦ PLift.up (f.2.1.symm.trans f.2.2.1),
        fun h ↦ ⟨fun _ ↦ a, rfl, h.down, fun i ↦ i.elim0⟩,
        fun f ↦ Subtype.ext (funext fun i ↦ by fin_cases i; exact f.2.1.symm), fun _ ↦ rfl⟩
    rw [pow_zero, Fintype.card_congr heq]
    by_cases hab : a = b
    · subst hab; simp
    · simp [Matrix.one_apply_ne hab, hab]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    let toS : StepWalk P (m + 1) a b → Σ c : {c : α // P c b}, StepWalk P m a c.1 := fun g ↦
      ⟨⟨g.1 (Fin.last m).castSucc, by
          have hp := g.2.2.2 (Fin.last m); rw [Fin.succ_last, g.2.2.1] at hp; exact hp⟩,
        ⟨g.1 ∘ Fin.castSucc, g.2.1, rfl, fun i ↦ by
          simpa [Fin.castSucc_succ] using g.2.2.2 i.castSucc⟩⟩
    let fromS : (Σ c : {c : α // P c b}, StepWalk P m a c.1) → StepWalk P (m + 1) a b :=
      fun ⟨c, f⟩ ↦ ⟨Fin.snoc (α := fun _ ↦ α) f.1 b, by simp [f.2.1], by simp, fun i ↦
        Fin.lastCases (by simpa [Fin.snoc_last, f.2.2.1] using c.2) (fun j ↦ by
          rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact f.2.2.2 j) i⟩
    have hlinv : Function.LeftInverse fromS toS := fun g ↦ by
      ext i; exact Fin.lastCases (by simp [fromS, toS, g.2.2.1]) (fun j ↦ by simp [fromS, toS]) i
    have hrinv : Function.RightInverse fromS toS := fun ⟨c, f⟩ ↦ by
      have hc : (toS (fromS ⟨c, f⟩)).1 = c := Subtype.ext (by simp [toS, fromS, f.2.2.1])
      refine Sigma.ext hc (heq_of_eqRec_eq
        (congrArg (fun z : {x : α // P x b} ↦ StepWalk P m a z.1) hc) ?_)
      apply Subtype.ext
      have hcast : ∀ (u v : {x : α // P x b}) (hu : u = v) (x : StepWalk P m a u.1),
          (congrArg (fun z : {x : α // P x b} ↦ StepWalk P m a z.1) hu ▸ x).1 = x.1 := by
        rintro u _ rfl x; rfl
      rw [hcast _ _ hc]; ext i; simp [toS, fromS]
    rw [Fintype.card_congr ⟨toS, fromS, hlinv, hrinv⟩, Fintype.card_sigma]; push_cast
    calc
      ∑ c : α, (M ^ m) a c * M c b
          = ∑ c ∈ Finset.univ.filter (fun c ↦ P c b), (M ^ m) a c := by
              rw [Finset.sum_filter]
              exact Finset.sum_congr rfl fun c _ ↦ by
                simp only [M, Matrix.of_apply]; split_ifs <;> ring
      _ = ∑ c : {c : α // P c b}, (M ^ m) a c.1 :=
            Finset.sum_subtype (Finset.univ.filter (fun c ↦ P c b))
              (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
              (fun c ↦ (M ^ m) a c)
      _ = ∑ c : {c : α // P c b}, (Fintype.card (StepWalk P m a c.1) : ℤ) :=
            Finset.sum_congr rfl fun c _ ↦ ih c.1

private lemma trace_perm_mul_pow_boole_eq_card {α : Type*} [Fintype α] [DecidableEq α]
    (σ : α → α) (P : α → α → Prop) [DecidableRel P] (m : ℕ) :
    ((Matrix.of fun x y : α ↦ if σ x = y then (1 : ℤ) else 0) *
      (Matrix.of fun x y : α ↦ if P x y then (1 : ℤ) else 0) ^ m).trace =
      (Fintype.card {f : Fin (m + 1) → α //
        f 0 = σ (f (Fin.last m)) ∧ ∀ i : Fin m, P (f i.castSucc) (f i.succ)} : ℤ) := by
  classical
  let J : Matrix α α ℤ := Matrix.of fun x y ↦ if σ x = y then 1 else 0
  have heq :
      {f : Fin (m + 1) → α //
        f 0 = σ (f (Fin.last m)) ∧ ∀ i : Fin m, P (f i.castSucc) (f i.succ)} ≃
        Σ a : α, StepWalk P m (σ a) a :=
    ⟨fun f ↦ ⟨f.1 (Fin.last m), ⟨f.1, f.2.1, rfl, f.2.2⟩⟩,
      fun ⟨_, g⟩ ↦ ⟨g.1, g.2.1.trans (congrArg σ g.2.2.1.symm), g.2.2.2⟩,
      fun _ ↦ rfl, fun ⟨_, _, _, rfl, _⟩ ↦ rfl⟩
  rw [Fintype.card_congr heq, Fintype.card_sigma]; push_cast
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (σ a)]
  · simpa [J] using matrix_pow_boole_apply_eq_card_stepWalk P m (σ a) a
  · intro b _ hb; simp [hb.symm]
  · simp

private lemma trace_pow_boole_eq_card_periodic {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → α → Prop) [DecidableRel P] (n : ℕ) [NeZero n] :
    ((Matrix.of fun x y : α ↦ if P x y then (1 : ℤ) else 0) ^ n).trace =
      (Fintype.card {s : ZMod n → α // ∀ i : ZMod n, P (s i) (s (i + 1))} : ℤ) := by
  have h1 : (Matrix.of fun x y : α ↦ if id x = y then (1 : ℤ) else 0) = 1 := by
    ext x y; by_cases hxy : x = y <;> simp [hxy, Matrix.one_apply]
  have htr := trace_perm_mul_pow_boole_eq_card id P n
  rw [h1, one_mul] at htr; dsimp only [id_eq] at htr; rw [htr]
  have heq :
      {f : Fin (n + 1) → α //
        f 0 = f (Fin.last n) ∧ ∀ i : Fin n, P (f i.castSucc) (f i.succ)} ≃
        {s : ZMod n → α // ∀ i : ZMod n, P (s i) (s (i + 1))} :=
    { toFun := fun ⟨f, hf0, hfstep⟩ ↦
        ⟨fun x ↦ f ⟨x.val, by have := ZMod.val_lt x; omega⟩, fun x ↦ by
          dsimp only
          have hx : x.val < n := ZMod.val_lt x; have hP := hfstep ⟨x.val, hx⟩
          have hv : (x + 1).val = (x.val + 1) % n := by simpa using zmod_add_natCast_val x 1
          by_cases hlt : x.val + 1 < n
          · have h1' : (x + 1).val = x.val + 1 := by rw [hv, Nat.mod_eq_of_lt hlt]
            rw [show (⟨(x + 1).val, _⟩ : Fin (n + 1)) = (⟨x.val, hx⟩ : Fin n).succ from Fin.ext h1']
            exact hP
          · have h0' : (x + 1).val = 0 := by rw [hv, show x.val + 1 = n by omega, Nat.mod_self]
            rw [show (⟨(x + 1).val, _⟩ : Fin (n + 1)) = 0 from Fin.ext h0', hf0,
              ← show (⟨x.val, hx⟩ : Fin n).succ = Fin.last n from Fin.ext (by simp; omega)]
            exact hP⟩
      invFun := fun s ↦ ⟨fun i ↦ s.1 (i.val : ZMod n), by simp,
        fun i ↦ by simpa [Fin.val_succ, Nat.cast_add] using s.2 (i.val : ZMod n)⟩
      left_inv := fun ⟨f, hf0, _⟩ ↦ by
        ext i; refine Fin.lastCases (by simp [hf0]) (fun j ↦ ?_) i
        simp only [Fin.val_castSucc, ZMod.val_natCast_of_lt j.isLt]; rfl
      right_inv := fun s ↦ by ext x; simp }
  rw [Fintype.card_congr heq]

private lemma legalWindow_step_eval {n k q : ℕ} (hk : 1 < k)
    (s : ZMod n → LegalWindow k q) (hs : ∀ i : ZMod n, singleWindowStep (s i) (s (i + 1)))
    (i : ZMod n) (j : Fin k) :
    s i j = s (i + (j.val : ZMod n)) ⟨0, by omega⟩ := by
  obtain ⟨jv, hjv⟩ := j
  induction jv generalizing i with
  | zero => simp
  | succ jv ih =>
    have hshift : s (i + 1) ⟨jv, by omega⟩ = s i ⟨jv + 1, hjv⟩ :=
      ((singleWindowStep_def (s i) (s (i + 1))).mp (hs i)).1 ⟨jv, by omega⟩
    rw [← hshift, ih (i + 1) (by omega),
      show i + 1 + (((⟨jv, by omega⟩ : Fin k).val : ℕ) : ZMod n) =
        i + (((⟨jv + 1, hjv⟩ : Fin k).val : ℕ) : ZMod n) by
          simp only [Nat.cast_add, Nat.cast_one]; ring]

private def localLoopEquivColoring {n k q : ℕ} (hk : 1 < k) (hkn : k < n) :
    (localCircularChordGraph n k).Coloring (Fin q) ≃
      {s : ZMod n → LegalWindow k q // ∀ i : ZMod n, singleWindowStep (s i) (s (i + 1))} where
  toFun C :=
    ⟨fun i ↦ ⟨fun j ↦ C (i + (j.val : ZMod n)), fun j hj ↦ by
        apply C.valid; rw [localCircularChordGraph_adj]
        have h10 : (1 : ZMod n) ≠ 0 :=
          by simpa using natCast_zmod_ne_zero (n := n) (a := 1) (by omega) (by omega)
        have hstep1 : i + (((⟨j.val + 1, hj⟩ : Fin k).val : ℕ) : ZMod n) =
            (i + (j.val : ZMod n)) + 1 := by simp only [Nat.cast_add, Nat.cast_one]; ring
        rw [hstep1]; exact ⟨(zmod_ne_add _ h10).symm, Or.inr (Or.inl rfl)⟩⟩,
      fun i ↦ by
        rw [singleWindowStep_iff (by omega)]
        refine ⟨fun j ↦ by dsimp only; congr 1; push_cast; ring, ?_⟩
        dsimp only; rw [Nat.cast_zero, add_zero]; apply C.valid; rw [localCircularChordGraph_adj]
        have hk0 : (k : ZMod n) ≠ 0 := natCast_zmod_ne_zero (by omega) hkn
        have hadd : i + 1 + ((k - 1 : ℕ) : ZMod n) = i + (k : ZMod n) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
        rw [hadd]; exact ⟨(zmod_ne_add i hk0).symm, Or.inr (Or.inr (Or.inr rfl))⟩⟩
  invFun s :=
    Coloring.mk (fun i ↦ s.1 i ⟨0, by omega⟩) fun {u v} huv ↦ by
      have hadj1 : ∀ x : ZMod n, s.1 x ⟨0, by omega⟩ ≠ s.1 (x + 1) ⟨0, by omega⟩ := fun x ↦ by
        simpa [legalWindow_step_eval hk s.1 s.2 x ⟨1, hk⟩] using
          ((s.1 x).adj_ne ⟨0, by omega⟩ hk).symm
      have hadjk : ∀ x : ZMod n,
          s.1 x ⟨0, by omega⟩ ≠ s.1 (x + (k : ZMod n)) ⟨0, by omega⟩ := fun x ↦ by
        have hstep := ((singleWindowStep_iff (by omega) (s.1 x) (s.1 (x + 1))).mp (s.2 x)).2
        have heval := legalWindow_step_eval hk s.1 s.2 (x + 1) ⟨k - 1, by omega⟩
        rw [show x + 1 + ((k - 1 : ℕ) : ZMod n) = x + (k : ZMod n) by
          rw [Nat.cast_sub (by omega), Nat.cast_one]; ring] at heval
        exact (heval ▸ hstep).symm
      rcases (localCircularChordGraph_adj n k u v).mp huv with ⟨_, h | h | h | h⟩
      · exact h ▸ hadj1 u
      · exact (h ▸ hadj1 v).symm
      · exact h ▸ hadjk u
      · exact (h ▸ hadjk v).symm
  left_inv C := by ext i; exact congrArg Fin.val (show C (i + ((0 : ℕ) : ZMod n)) = C i by simp)
  right_inv s := by ext i j; exact congrArg Fin.val (legalWindow_step_eval hk s.1 s.2 i j).symm

/-- For `1 < k < n`, the local chromatic count `localChromaticCount n k q` equals
$\mathrm{tr}(A_{k,q}^n)$, where $A_{k,q}$ is `singleWindowMatrix k q`. -/
theorem localChromaticCount_eq_trace {n k q : ℕ} (hk : 1 < k) (hkn : k < n) :
    localChromaticCount n k q = ((singleWindowMatrix k q) ^ n).trace := by
  classical
  have hne : NeZero n := ⟨by omega⟩
  rw [localChromaticCount_eq_natCard, singleWindowMatrix_def, Nat.card_eq_fintype_card,
    Fintype.card_congr (localLoopEquivColoring hk hkn)]
  exact (trace_pow_boole_eq_card_periodic singleWindowStep n).symm

/-- For odd `n` with `1 < k < n`, the chromatic count `chromaticCount n k q` equals
$\mathrm{tr}(A_{k,q}^n)$. -/
theorem chromaticCount_eq_trace_of_odd {n k q : ℕ} (hn : Odd n) (hk : 1 < k) (hkn : k < n) :
    chromaticCount n k q = ((singleWindowMatrix k q) ^ n).trace := by
  rw [chromaticCount_eq_local_of_odd hn, localChromaticCount_eq_trace hk hkn]

private def pairedLoopEquivPairedWalk {m k q : ℕ} (hk : 1 < k) (hm : 0 < m) :
    {s : ZMod (2 * m) → LegalWindow k q //
        (∀ i : ZMod (2 * m), singleWindowStep (s i) (s (i + 1))) ∧
        (∀ i : ZMod (2 * m), s i ⟨0, by omega⟩ ≠ s (i + (m : ZMod (2 * m))) ⟨0, by omega⟩)} ≃
      {f : Fin (m + 1) → PairedWindow k q //
        f 0 = pairedSwap (f (Fin.last m)) ∧
        ∀ i : Fin m, pairedWindowStep (f i.castSucc) (f i.succ)} :=
  have hne : NeZero (2 * m) := ⟨by omega⟩
  have h2m : ((2 * m : ℕ) : ZMod (2 * m)) = 0 := ZMod.natCast_self (2 * m)
  let gOf (f : Fin (m + 1) → PairedWindow k q) (x : ZMod (2 * m)) : LegalWindow k q :=
    if hxm : x.val < m then (f ⟨x.val, Nat.lt_succ_of_lt hxm⟩).fst
    else (f ⟨x.val - m, by have := ZMod.val_lt x; omega⟩).snd
  have hg_eval : ∀ (f : Fin (m + 1) → PairedWindow k q)
      (hf0 : f 0 = pairedSwap (f (Fin.last m))) (r : ℕ) (hr : r ≤ m),
      gOf f (r : ZMod (2 * m)) = (f ⟨r, Nat.lt_succ_of_le hr⟩).fst ∧
      gOf f ((r + m : ℕ) : ZMod (2 * m)) = (f ⟨r, Nat.lt_succ_of_le hr⟩).snd := by
    intro f hf0 r hr
    by_cases hrm : r < m
    · have hv1 : (r : ZMod (2 * m)).val = r := ZMod.val_natCast_of_lt (by omega)
      have hv2 : ((r + m : ℕ) : ZMod (2 * m)).val = r + m := ZMod.val_natCast_of_lt (by omega)
      refine ⟨by dsimp only [gOf]; split_ifs with h1
                 · exact congrArg (fun idx ↦ (f idx).fst) (Fin.ext hv1)
                 · omega,
              by dsimp only [gOf]; split_ifs with h2
                 · omega
                 · exact congrArg (fun idx ↦ (f idx).snd)
                     (Fin.ext (by dsimp only; rw [hv2]; omega))⟩
    · have hrm_eq : r = m := by omega
      subst hrm_eq
      have hv1 : (r : ZMod (2 * r)).val = r := ZMod.val_natCast_of_lt (by omega)
      have hv2 : ((r + r : ℕ) : ZMod (2 * r)).val = 0 := by
        rw [show r + r = 2 * r by omega, ZMod.val_natCast, Nat.mod_self]
      have hlast : (⟨r, Nat.lt_succ_of_le (le_refl r)⟩ : Fin (r + 1)) = Fin.last r := rfl
      refine ⟨by dsimp only [gOf]; split_ifs with h1
                 · omega
                 · rw [hlast, show (⟨(r : ZMod (2 * r)).val - r, _⟩ : Fin (r + 1)) = 0 from
                     Fin.ext (by simp [hv1]), hf0, pairedSwap_snd],
              by dsimp only [gOf]; split_ifs with h2
                 · rw [hlast, show (⟨((r + r : ℕ) : ZMod (2 * r)).val, _⟩ : Fin (r + 1)) = 0 from
                     Fin.ext hv2, hf0, pairedSwap_fst]
                 · omega⟩
  { toFun := fun s ↦
      ⟨fun i ↦ ⟨s.1 (i.val : ZMod (2 * m)), s.1 ((i.val + m : ℕ) : ZMod (2 * m)), fun j ↦ by
          rw [legalWindow_step_eval hk s.1 s.2.1 _ j, legalWindow_step_eval hk s.1 s.2.1 _ j,
            show ((i.val + m : ℕ) : ZMod (2 * m)) + (j.val : ZMod (2 * m)) =
              ((i.val : ZMod (2 * m)) + (j.val : ZMod (2 * m))) + (m : ZMod (2 * m)) by
                push_cast; ring]
          exact s.2.2 _⟩,
        ⟨by
          ext j
          · simp only [pairedSwap_fst, Fin.val_zero, Fin.val_last]
            congr 2; rw [Nat.cast_zero, show m + m = 2 * m by omega, h2m]
          · simp only [pairedSwap_snd, Fin.val_zero, Fin.val_last, zero_add],
        fun i ↦ by
          rw [pairedWindowStep_iff]
          constructor
          · simpa [Fin.val_succ, Fin.val_castSucc, Nat.cast_add] using
              s.2.1 (i.val : ZMod (2 * m))
          · dsimp only
            have hadd : ((i.succ.val + m : ℕ) : ZMod (2 * m)) =
                ((i.castSucc.val + m : ℕ) : ZMod (2 * m)) + 1 := by
              simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; ring
            rw [hadd]; exact s.2.1 ((i.castSucc.val + m : ℕ) : ZMod (2 * m))⟩⟩
    invFun := fun ⟨f, hf0, hfstep⟩ ↦
      ⟨gOf f,
        ⟨fun x ↦ by
          have hx_lt : x.val < 2 * m := ZMod.val_lt x
          have hx_eq : x = (x.val : ZMod (2 * m)) := (ZMod.natCast_zmod_val x).symm
          by_cases hxm : x.val < m
          · rw [hx_eq, ← Nat.cast_one, ← Nat.cast_add, (hg_eval f hf0 x.val hxm.le).1,
              (hg_eval f hf0 (x.val + 1) hxm).1]
            exact ((pairedWindowStep_iff _ _).mp (hfstep ⟨x.val, hxm⟩)).1
          · set r := x.val - m; have hr : r < m := by omega
            have hxr : x = ((r + m : ℕ) : ZMod (2 * m)) := by
              rw [show r + m = x.val by omega, ZMod.natCast_zmod_val]
            have hx1r : x + 1 = ((r + 1 + m : ℕ) : ZMod (2 * m)) := by
              rw [hxr, ← Nat.cast_one, ← Nat.cast_add]; congr 1; omega
            rw [hx1r, hxr, (hg_eval f hf0 r hr.le).2, (hg_eval f hf0 (r + 1) hr).2]
            exact ((pairedWindowStep_iff _ _).mp (hfstep ⟨r, hr⟩)).2,
        fun x ↦ by
          have hx_lt : x.val < 2 * m := ZMod.val_lt x
          by_cases hxm : x.val < m
          · have hx_eq : x = (x.val : ZMod (2 * m)) := (ZMod.natCast_zmod_val x).symm
            rw [hx_eq, ← Nat.cast_add, (hg_eval f hf0 x.val hxm.le).1,
              (hg_eval f hf0 x.val hxm.le).2]
            exact (f ⟨x.val, Nat.lt_succ_of_lt hxm⟩).compat ⟨0, by omega⟩
          · set r := x.val - m; have hr : r < m := by omega
            have hxr : x = ((r + m : ℕ) : ZMod (2 * m)) := by
              rw [show r + m = x.val by omega, ZMod.natCast_zmod_val]
            have hxmr : x + (m : ZMod (2 * m)) = (r : ZMod (2 * m)) := by
              rw [hxr, ← Nat.cast_add, show r + m + m = r + 2 * m by omega,
                Nat.cast_add, h2m, add_zero]
            rw [hxmr, hxr, (hg_eval f hf0 r hr.le).2, (hg_eval f hf0 r hr.le).1]
            exact ((f ⟨r, Nat.lt_succ_of_lt hr⟩).compat ⟨0, by omega⟩).symm⟩⟩
    left_inv := fun s ↦ by
      ext x j; have hx_lt : x.val < 2 * m := ZMod.val_lt x
      dsimp only [gOf]; split_ifs with hxm
      · simp
      · simp [show ((x.val - m + m : ℕ) : ZMod (2 * m)) = x by
          rw [Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]]
    right_inv := fun ⟨f, hf0, _⟩ ↦ by
      ext i j
      · exact congrArg (fun w ↦ (w j).val) (hg_eval f hf0 i.val (Nat.le_of_lt_succ i.isLt)).1
      · exact congrArg (fun w ↦ (w j).val) (hg_eval f hf0 i.val (Nat.le_of_lt_succ i.isLt)).2 }

/-- Exact paired-window trace formula for even-length graphs $\mathcal{C}_{2m}^{(k)}$:
for all `1 < k ≤ m` and `q : ℕ`, `chromaticCount (2 * m) k q = tr(J * M ^ m)`, where `J` is
`pairedSwapMatrix k q` and `M` is `pairedShiftMatrix k q`. -/
theorem chromaticCount_two_mul_eq_trace {m k q : ℕ} (hk : 1 < k) (hkm : k ≤ m) :
    chromaticCount (2 * m) k q = (pairedSwapMatrix k q * (pairedShiftMatrix k q) ^ m).trace := by
  classical
  have hne : NeZero (2 * m) := ⟨by omega⟩
  have hm0 : (m : ZMod (2 * m)) ≠ 0 := natCast_zmod_ne_zero (by omega) (by omega)
  have heven : Even (2 * m) := even_two_mul m
  have hhalf : (2 * m) / 2 = m := by omega
  have hcol_split :
      (circularChordGraph (2 * m) k).Coloring (Fin q) ≃
        {C : (localCircularChordGraph (2 * m) k).Coloring (Fin q) //
          ∀ x : ZMod (2 * m), C x ≠ C (x + (m : ZMod (2 * m)))} :=
    { toFun := fun C ↦
        ⟨Coloring.mk C fun {u v} huv ↦
            C.valid (localCircularChordGraph_le_circularChordGraph (2 * m) k huv),
          fun x ↦ C.valid ((circularChordGraph_adj (2 * m) k x (x + (m : ZMod (2 * m)))).mpr
            ⟨zmod_ne_add x hm0,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨heven, Or.inl (by rw [hhalf])⟩)))⟩)⟩
      invFun := fun C ↦
        Coloring.mk C.1 fun {u v} huv ↦ by
          rcases (circularChordGraph_adj (2 * m) k u v).mp huv with
            ⟨huvne, h | h | h | h | ⟨_, h | h⟩⟩
          · exact C.1.valid ((localCircularChordGraph_adj (2 * m) k u v).mpr ⟨huvne, Or.inl h⟩)
          · exact C.1.valid
              ((localCircularChordGraph_adj (2 * m) k u v).mpr ⟨huvne, Or.inr (Or.inl h)⟩)
          · exact C.1.valid
              ((localCircularChordGraph_adj (2 * m) k u v).mpr
                ⟨huvne, Or.inr (Or.inr (Or.inl h))⟩)
          · exact C.1.valid
              ((localCircularChordGraph_adj (2 * m) k u v).mpr
                ⟨huvne, Or.inr (Or.inr (Or.inr h))⟩)
          · rw [hhalf] at h; exact h ▸ C.2 u
          · rw [hhalf] at h; exact (h ▸ C.2 v).symm
      left_inv := fun C ↦ by ext x; rfl
      right_inv := fun C ↦ Subtype.ext (by ext x; rfl) }
  have hmid :
      {C : (localCircularChordGraph (2 * m) k).Coloring (Fin q) //
          ∀ x : ZMod (2 * m), C x ≠ C (x + (m : ZMod (2 * m)))} ≃
        {s : ZMod (2 * m) → LegalWindow k q //
          (∀ i : ZMod (2 * m), singleWindowStep (s i) (s (i + 1))) ∧
          (∀ i : ZMod (2 * m), s i ⟨0, by omega⟩ ≠ s (i + (m : ZMod (2 * m))) ⟨0, by omega⟩)} :=
    { toFun := fun C ↦ ⟨(localLoopEquivColoring hk (by omega) C.1).1,
        (localLoopEquivColoring hk (by omega) C.1).2, fun i ↦ by
          dsimp only [localLoopEquivColoring]; simpa using C.2 i⟩
      invFun := fun s ↦ ⟨(localLoopEquivColoring hk (by omega)).symm ⟨s.1, s.2.1⟩, fun x ↦ s.2.2 x⟩
      left_inv := fun C ↦ Subtype.ext ((localLoopEquivColoring hk (by omega)).left_inv C.1)
      right_inv := fun s ↦ by
        ext x j; exact congrArg (fun u : {t : ZMod (2 * m) → LegalWindow k q //
          ∀ i, singleWindowStep (t i) (t (i + 1))} ↦ (u.1 x j).val)
          ((localLoopEquivColoring hk (by omega)).right_inv ⟨s.1, s.2.1⟩) }
  have heq := hcol_split.trans (hmid.trans (pairedLoopEquivPairedWalk hk (by omega)))
  rw [chromaticCount_eq_natCard, pairedSwapMatrix_def, pairedShiftMatrix_def,
    Nat.card_eq_fintype_card, Fintype.card_congr heq]
  exact (trace_perm_mul_pow_boole_eq_card pairedSwap pairedWindowStep m).symm

/-- For odd `m`, `tr(J * M ^ m) = tr((J * M) ^ m)` because `J` is a commuting involution. -/
theorem trace_pairedSwap_mul_pow_odd (k q : ℕ) {m : ℕ} (hm : Odd m) :
    (pairedSwapMatrix k q * (pairedShiftMatrix k q) ^ m).trace =
      ((pairedSwapMatrix k q * pairedShiftMatrix k q) ^ m).trace := by
  have hcomm : Commute (pairedSwapMatrix k q) (pairedShiftMatrix k q) :=
    pairedSwapMatrix_comm_pairedShiftMatrix k q
  rw [hcomm.mul_pow]
  obtain ⟨r, rfl⟩ := hm
  rw [show (pairedSwapMatrix k q) ^ (2 * r + 1) = pairedSwapMatrix k q by
    rw [pow_add, pow_mul, sq, pairedSwapMatrix_mul_self, one_pow, one_mul, pow_one]]

/-- When `m` is odd (`2 * m ≡ 2 [MOD 4]`) and `1 < k ≤ m`, `chromaticCount (2 * m) k q` equals
`tr((J * M) ^ m)`. -/
theorem chromaticCount_two_mul_eq_trace_of_odd {m k q : ℕ}
    (hm : Odd m) (hk : 1 < k) (hkm : k ≤ m) :
    chromaticCount (2 * m) k q = ((pairedSwapMatrix k q * pairedShiftMatrix k q) ^ m).trace := by
  rw [chromaticCount_two_mul_eq_trace hk hkm, trace_pairedSwap_mul_pow_odd k q hm]

end WalkTrace

/-! ### Cayley–Hamilton, Trace Recurrences, Skolem–Mahler–Lech, and Unconditional C-Finiteness -/

section LinearRecurrenceTheory

/-- The Cayley–Hamilton theorem: every square matrix over a commutative ring is annihilated by its
characteristic polynomial. -/
theorem cayley_hamilton {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) : Polynomial.aeval A A.charpoly = 0 :=
  Matrix.aeval_self_charpoly A

private lemma aeval_shift_trace_mul_pow {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (B M : Matrix ι ι R) (P : R[X]) (n : ℕ) :
    Polynomial.aeval (LinearMap.funLeft R R Nat.succ) P (fun m ↦ (B * M ^ m).trace) n =
      (B * M ^ n * Polynomial.aeval M P).trace := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, hp, hq, mul_add, Matrix.trace_add]
  | monomial k a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, Pi.smul_apply, LinearRecurrence.funLeft_succ_pow_apply, smul_eq_mul]
    rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, mul_assoc, ← pow_add]

/-- For any square matrices `B, M` over a commutative ring, the sequence `n ↦ tr(B * M ^ n)`
satisfies the monic linear recurrence determined by `M.charpoly`. -/
theorem isSolution_ofMonic_charpoly_trace_mul_pow {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (B M : Matrix ι ι R) :
    (LinearRecurrence.ofMonic M.charpoly).IsSolution (fun n ↦ (B * M ^ n).trace) := by
  rw [LinearRecurrence.isSolution_ofMonic_iff M.charpoly_monic]
  ext n
  rw [Pi.zero_apply, aeval_shift_trace_mul_pow, cayley_hamilton, mul_zero, Matrix.trace_zero]

/-- For any square matrix `M` over a commutative ring, the power-trace sequence `n ↦ tr(M ^ n)`
satisfies the monic linear recurrence determined by `M.charpoly`. -/
theorem isSolution_ofMonic_charpoly_trace_pow {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) :
    (LinearRecurrence.ofMonic M.charpoly).IsSolution (fun n ↦ (M ^ n).trace) := by
  simpa using isSolution_ofMonic_charpoly_trace_mul_pow 1 M

/-- For any square matrices `B, M` over a commutative ring, `n ↦ tr(B * M ^ n)` is C-finite. -/
theorem isCFinite_trace_mul_pow {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (B M : Matrix ι ι R) :
    LinearRecurrence.IsCFinite (fun n ↦ (B * M ^ n).trace) :=
  (isSolution_ofMonic_charpoly_trace_mul_pow B M).isCFinite

/-- For any square matrix `M` over a commutative ring, `n ↦ tr(M ^ n)` is C-finite. -/
theorem isCFinite_trace_pow {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) :
    LinearRecurrence.IsCFinite (fun n ↦ (M ^ n).trace) :=
  (isSolution_ofMonic_charpoly_trace_pow M).isCFinite

/-- The Skolem–Mahler–Lech theorem: the zero set of a C-finite sequence over a field of
characteristic zero is the union of a finite set and finitely many arithmetic progressions. -/
theorem skolem_mahler_lech {K : Type*} [Field K] [CharZero K] {u : ℕ → K}
    (hu : LinearRecurrence.IsCFinite u) :
    LinearRecurrence.IsSkolemZeroSet {n : ℕ | u n = 0} :=
  hu.isSkolemZeroSet_zeroSet

private lemma aeval_sq_shift_two_mul_add {R : Type*} [CommRing R] (P : R[X]) (u : ℕ → R)
    (b m : ℕ) :
    Polynomial.aeval ((LinearMap.funLeft R R Nat.succ) ^ 2) P u (2 * m + b) =
      Polynomial.aeval (LinearMap.funLeft R R Nat.succ) P (fun j ↦ u (2 * j + b)) m := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, hp, hq]
  | monomial d a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, Pi.smul_apply, ← pow_mul, LinearRecurrence.funLeft_succ_pow_apply]
    exact congrArg (a • u ·) (by omega)

private lemma isCFinite_of_even_odd {R : Type*} [CommRing R] [Nontrivial R] {u : ℕ → R}
    (heven : LinearRecurrence.IsCFinite (fun m ↦ u (2 * m)))
    (hodd : LinearRecurrence.IsCFinite (fun m ↦ u (2 * m + 1))) :
    LinearRecurrence.IsCFinite u := by
  let T := LinearMap.funLeft R R Nat.succ
  obtain ⟨P₀, hP₀m, hP₀⟩ :=
    (LinearRecurrence.isCFinite_iff_exists_monic_aeval_eq_zero _).mp heven
  obtain ⟨P₁, hP₁m, hP₁⟩ :=
    (LinearRecurrence.isCFinite_iff_exists_monic_aeval_eq_zero _).mp hodd
  refine (LinearRecurrence.isCFinite_iff_exists_monic_aeval_eq_zero u).mpr
    ⟨(P₀ * P₁).comp (X ^ 2), (hP₀m.mul hP₁m).comp (monic_X_pow 2) (by simp), ?_⟩
  have hcomp : Polynomial.aeval T ((P₀ * P₁).comp (X ^ 2)) = Polynomial.aeval (T ^ 2) (P₀ * P₁) :=
    by rw [aeval_comp, map_pow, aeval_X]
  rw [hcomp]
  have hann0 : Polynomial.aeval T (P₀ * P₁) (fun j ↦ u (2 * j)) = 0 := by
    rw [mul_comm, map_mul, mul_apply_eq_comp, hP₀, map_zero]
  have hann1 : Polynomial.aeval T (P₀ * P₁) (fun j ↦ u (2 * j + 1)) = 0 := by
    rw [map_mul, mul_apply_eq_comp, hP₁, map_zero]
  ext r; rw [Pi.zero_apply]
  rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
  · exact (aeval_sq_shift_two_mul_add (P₀ * P₁) u 0 m).trans (congrFun hann0 m)
  · exact (aeval_sq_shift_two_mul_add (P₀ * P₁) u 1 m).trans (congrFun hann1 m)

/-- For every `k > 1` and `q : ℕ`, the shifted chromatic-count sequence
`r ↦ chromaticCount (r + 2 * k) k q` satisfies a linear homogeneous recurrence with constant
integer coefficients. -/
theorem isCFinite_chromaticCount_shift {k : ℕ} (hk : 1 < k) (q : ℕ) :
    LinearRecurrence.IsCFinite (fun r : ℕ ↦ chromaticCount (r + 2 * k) k q) := by
  refine isCFinite_of_even_odd ?_ ?_
  · have hev : (fun m : ℕ ↦ chromaticCount (2 * m + 2 * k) k q) =
        fun m ↦ (pairedSwapMatrix k q * (pairedShiftMatrix k q) ^ k *
          (pairedShiftMatrix k q) ^ m).trace := by
      ext m
      rw [show 2 * m + 2 * k = 2 * (k + m) by omega,
        chromaticCount_two_mul_eq_trace hk (Nat.le_add_right k m), pow_add, mul_assoc]
    rw [hev]; exact isCFinite_trace_mul_pow _ _
  · have hod : (fun m : ℕ ↦ chromaticCount (2 * m + 1 + 2 * k) k q) =
        fun m ↦ ((singleWindowMatrix k q) ^ (2 * k + 1) *
          ((singleWindowMatrix k q) ^ 2) ^ m).trace := by
      ext m
      rw [chromaticCount_eq_trace_of_odd ⟨m + k, by omega⟩ hk (by omega),
        show 2 * m + 1 + 2 * k = (2 * k + 1) + 2 * m by omega, pow_add, pow_mul]
    rw [hod]; exact isCFinite_trace_mul_pow _ _

/-- The `3`-coloring sequence `r ↦ threeColorCount (r + 6)` of $\mathcal{C}_{r+6}^{(3)}$ is
unconditionally C-finite over `ℤ`. -/
theorem isCFinite_threeColorCount_add_six :
    LinearRecurrence.IsCFinite (fun r : ℕ ↦ threeColorCount (r + 6)) := by
  simpa [threeColorCount_eq_chromaticCount] using
    isCFinite_chromaticCount_shift (k := 3) (by omega) 3

end LinearRecurrenceTheory

/-! ### Even-$n$ Row-Sum Bounds and Trace Counterexamples -/

section BoundsAndCounterexamples

private abbrev Code54 : Type := Fin 3 × Fin 2 × Fin 3 × Fin 3

private def otherColor (x y : Fin 3) : Fin 3 :=
  ⟨(6 - x.val - y.val) % 3, Nat.mod_lt _ (by omega)⟩

private def initSecond (a₀ : Fin 3) (d : Fin 2) : Fin 3 :=
  ⟨(a₀.val + d.val + 1) % 3, Nat.mod_lt _ (by omega)⟩

private def uninitSecond (a₀ b₀ : Fin 3) : Fin 2 :=
  if b₀.val = (a₀.val + 1) % 3 then 0 else 1

private def stepColorPair (x y t : Fin 3) : Fin 3 × Fin 3 :=
  match t.val with
  | 0 => (y, x)
  | 1 => (y, otherColor x y)
  | _ => (otherColor x y, x)

private def unstepColorPair (x y u v : Fin 3) : Fin 3 :=
  if u = y then (if v = x then 0 else 1) else 2

private lemma initSecond_valid : ∀ (a₀ : Fin 3) (d : Fin 2), a₀ ≠ initSecond a₀ d := by decide

private lemma uninitSecond_left :
    ∀ (a₀ : Fin 3) (d : Fin 2), uninitSecond a₀ (initSecond a₀ d) = d := by decide

private lemma uninitSecond_right :
    ∀ (a₀ b₀ : Fin 3), a₀ ≠ b₀ → initSecond a₀ (uninitSecond a₀ b₀) = b₀ := by decide

private lemma stepColorPair_valid :
    ∀ (x y t : Fin 3), x ≠ y →
      (stepColorPair x y t).1 ≠ x ∧ (stepColorPair x y t).2 ≠ y ∧
        (stepColorPair x y t).1 ≠ (stepColorPair x y t).2 := by decide

private lemma unstepColorPair_left :
    ∀ (x y t : Fin 3), x ≠ y →
      unstepColorPair x y (stepColorPair x y t).1 (stepColorPair x y t).2 = t := by decide

private lemma unstepColorPair_right :
    ∀ (x y u v : Fin 3), x ≠ y → u ≠ x → v ≠ y → u ≠ v →
      stepColorPair x y (unstepColorPair x y u v) = (u, v) := by decide

private def mkTripleWindow (a₀ a₁ a₂ : Fin 3) (h01 : a₁ ≠ a₀) (h12 : a₂ ≠ a₁) :
    LegalWindow 3 3 :=
  ⟨![a₀, a₁, a₂], fun i hi ↦ by
    fin_cases i
    · exact h01
    · exact h12
    · exact absurd hi (by decide)⟩

private def code54Equiv : Code54 ≃ PairedWindow 3 3 where
  toFun := fun ⟨a₀, d, t₁, t₂⟩ ↦
    let b₀ := initSecond a₀ d
    have h0 : a₀ ≠ b₀ := initSecond_valid a₀ d
    let p₁ := stepColorPair a₀ b₀ t₁
    have hp₁ := stepColorPair_valid a₀ b₀ t₁ h0
    let p₂ := stepColorPair p₁.1 p₁.2 t₂
    have hp₂ := stepColorPair_valid p₁.1 p₁.2 t₂ hp₁.2.2
    ⟨mkTripleWindow a₀ p₁.1 p₂.1 hp₁.1 hp₂.1,
      mkTripleWindow b₀ p₁.2 p₂.2 hp₁.2.1 hp₂.2.1,
      fun j ↦ by fin_cases j <;> first | exact h0 | exact hp₁.2.2 | exact hp₂.2.2⟩
  invFun p :=
    (p.fst 0, uninitSecond (p.fst 0) (p.snd 0),
      unstepColorPair (p.fst 0) (p.snd 0) (p.fst 1) (p.snd 1),
      unstepColorPair (p.fst 1) (p.snd 1) (p.fst 2) (p.snd 2))
  left_inv := fun ⟨a₀, d, t₁, t₂⟩ ↦ by
    have h0 := initSecond_valid a₀ d
    have hp₁ := stepColorPair_valid a₀ (initSecond a₀ d) t₁ h0
    change (a₀, uninitSecond a₀ (initSecond a₀ d),
      unstepColorPair a₀ (initSecond a₀ d) (stepColorPair a₀ (initSecond a₀ d) t₁).1
        (stepColorPair a₀ (initSecond a₀ d) t₁).2,
      unstepColorPair (stepColorPair a₀ (initSecond a₀ d) t₁).1
        (stepColorPair a₀ (initSecond a₀ d) t₁).2
        (stepColorPair (stepColorPair a₀ (initSecond a₀ d) t₁).1
          (stepColorPair a₀ (initSecond a₀ d) t₁).2 t₂).1
        (stepColorPair (stepColorPair a₀ (initSecond a₀ d) t₁).1
          (stepColorPair a₀ (initSecond a₀ d) t₁).2 t₂).2) = (a₀, d, t₁, t₂)
    rw [uninitSecond_left, unstepColorPair_left _ _ _ h0, unstepColorPair_left _ _ _ hp₁.2.2]
  right_inv p := by
    have hb₀ := uninitSecond_right (p.fst 0) (p.snd 0) (p.compat 0)
    have hp₁ := unstepColorPair_right (p.fst 0) (p.snd 0) (p.fst 1) (p.snd 1)
      (p.compat 0) (p.fst.adj_ne 0 (by omega)) (p.snd.adj_ne 0 (by omega)) (p.compat 1)
    have hp₂ := unstepColorPair_right (p.fst 1) (p.snd 1) (p.fst 2) (p.snd 2)
      (p.compat 1) (p.fst.adj_ne 1 (by omega)) (p.snd.adj_ne 1 (by omega)) (p.compat 2)
    ext j <;> (fin_cases j <;> simp [mkTripleWindow, hb₀, hp₁, hp₂])

private def code54Succs (c : Code54) : List Code54 :=
  let ⟨a₀, d, t₁, t₂⟩ := c
  let b₀ := initSecond a₀ d
  let p₁ := stepColorPair a₀ b₀ t₁
  let p₂ := stepColorPair p₁.1 p₁.2 t₂
  let d' := uninitSecond p₁.1 p₁.2
  ([0, 1, 2] : List (Fin 3)).filterMap fun t₃ ↦
    if (stepColorPair p₂.1 p₂.2 t₃).1 ≠ a₀ ∧ (stepColorPair p₂.1 p₂.2 t₃).2 ≠ b₀ then
      some (p₁.1, d', t₂, t₃)
    else none

private lemma code54Succs_nodup (c : Code54) : (code54Succs c).Nodup := by
  rcases c with ⟨a₀, d, t₁, t₂⟩
  refine List.Nodup.filterMap ?_ (by decide : ([0, 1, 2] : List (Fin 3)).Nodup)
  intro x y z hx hy
  rw [Option.mem_def] at hx hy
  split_ifs at hx hy
  simp only [Option.some.injEq] at hx hy
  exact congrArg (fun q : Code54 ↦ q.2.2.2) (hx.trans hy.symm)

private lemma mem_code54Succs_iff (c c' : Code54) :
    c' ∈ code54Succs c ↔ pairedWindowStep (code54Equiv c) (code54Equiv c') := by
  rw [pairedWindowStep_iff, singleWindowStep_iff (by omega), singleWindowStep_iff (by omega)]
  have h2 : ∀ P : Fin (3 - 1) → Prop, (∀ i, P i) ↔ P 0 ∧ P 1 := fun _ ↦ Fin.forall_fin_two
  rw [h2, h2]
  rcases c with ⟨a₀, d, t₁, t₂⟩
  rcases c' with ⟨a₀', d', t₁', t₂'⟩
  have h0 := initSecond_valid a₀ d
  have hp₁ := stepColorPair_valid a₀ (initSecond a₀ d) t₁ h0
  simp only [code54Succs, List.mem_filterMap]
  let b₀ := initSecond a₀ d
  let p₁ := stepColorPair a₀ b₀ t₁
  let p₂ := stepColorPair p₁.1 p₁.2 t₂
  change (∃ a ∈ ([0, 1, 2] : List (Fin 3)),
      (if (stepColorPair p₂.1 p₂.2 a).1 ≠ a₀ ∧ (stepColorPair p₂.1 p₂.2 a).2 ≠ b₀
        then some (p₁.1, uninitSecond p₁.1 p₁.2, t₂, a) else none) =
      some (a₀', d', t₁', t₂')) ↔
    ((a₀' = p₁.1 ∧ (stepColorPair a₀' (initSecond a₀' d') t₁').1 = p₂.1) ∧
      (stepColorPair (stepColorPair a₀' (initSecond a₀' d') t₁').1
        (stepColorPair a₀' (initSecond a₀' d') t₁').2 t₂').1 ≠ a₀) ∧
    ((initSecond a₀' d' = p₁.2 ∧ (stepColorPair a₀' (initSecond a₀' d') t₁').2 = p₂.2) ∧
      (stepColorPair (stepColorPair a₀' (initSecond a₀' d') t₁').1
        (stepColorPair a₀' (initSecond a₀' d') t₁').2 t₂').2 ≠ b₀)
  refine ⟨?_, ?_⟩
  · rintro ⟨t₃, _, ht₃⟩
    split_ifs at ht₃ with hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at ht₃
    rcases ht₃ with ⟨rfl, rfl, rfl, rfl⟩
    rw [uninitSecond_right _ _ hp₁.2.2]
    exact ⟨⟨⟨rfl, rfl⟩, hcond.1⟩, ⟨⟨rfl, rfl⟩, hcond.2⟩⟩
  · rintro ⟨⟨⟨ha0, ha1⟩, hne1⟩, ⟨⟨hb0, hb1⟩, hne2⟩⟩
    subst ha0
    have hd' : d' = uninitSecond (stepColorPair a₀ (initSecond a₀ d) t₁).1
        (stepColorPair a₀ (initSecond a₀ d) t₁).2 := by rw [← hb0, uninitSecond_left]
    subst hd'
    rw [hb0] at ha1 hb1 hne1 hne2
    have ht1' : t₁' = t₂ := by
      have hL := unstepColorPair_left (stepColorPair a₀ (initSecond a₀ d) t₁).1
        (stepColorPair a₀ (initSecond a₀ d) t₁).2 t₂ hp₁.2.2
      have hR := unstepColorPair_left (stepColorPair a₀ (initSecond a₀ d) t₁).1
        (stepColorPair a₀ (initSecond a₀ d) t₁).2 t₁' hp₁.2.2
      rw [ha1, hb1] at hR; exact hR.symm.trans hL
    subst ht1'
    refine ⟨t₂', by fin_cases t₂' <;> decide, ?_⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hne1, hne2⟩ h]

private def fin54ToCode (i : Fin 54) : Code54 :=
  (⟨i.val % 3, Nat.mod_lt _ (by omega)⟩,
    ⟨(i.val / 3) % 2, Nat.mod_lt _ (by omega)⟩,
    ⟨(i.val / 6) % 3, Nat.mod_lt _ (by omega)⟩,
    ⟨i.val / 18, by omega⟩)

private def fin54EquivCode : Fin 54 ≃ Code54 where
  toFun := fin54ToCode
  invFun := fun ⟨a₀, d, t₁, t₂⟩ ↦
    ⟨a₀.val + 3 * d.val + 6 * t₁.val + 18 * t₂.val, by omega⟩
  left_inv i := by dsimp only [fin54ToCode]; apply Fin.ext; dsimp only; omega
  right_inv := fun ⟨a₀, d, t₁, t₂⟩ ↦ by
    have := a₀.isLt; have := d.isLt; have := t₁.isLt; have := t₂.isLt
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) <;>
      (dsimp only [fin54ToCode]; omega)

private def code54WalkCount : ℕ → Code54 → Code54 → ℕ
  | 0, c, c' => if c = c' then 1 else 0
  | m + 1, c, c' => ((code54Succs c).map fun k ↦ code54WalkCount m k c').sum

private def code54RowSum : ℕ → Code54 → ℕ
  | 0, _ => 1
  | m + 1, c => ((code54Succs c).map (code54RowSum m)).sum

private lemma pairedShiftMatrix_three_pow_apply (m : ℕ) (c c' : Code54) :
    ((pairedShiftMatrix 3 3) ^ m) (code54Equiv c) (code54Equiv c') =
      (code54WalkCount m c c' : ℤ) := by
  induction m generalizing c with
  | zero =>
    rw [pow_zero, code54WalkCount]
    by_cases h : c = c'
    · subst h; simp
    · simp [Matrix.one_apply_ne (code54Equiv.injective.ne h), h]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply, ← code54Equiv.sum_comp]
    simp_rw [pairedShiftMatrix_apply, ← mem_code54Succs_iff, ih]
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    rw [show Finset.univ.filter (fun k ↦ k ∈ code54Succs c) = (code54Succs c).toFinset by
      ext k; simp]
    rw [← Nat.cast_sum, List.sum_toFinset _ (code54Succs_nodup c)]; rfl

private lemma sum_code54WalkCount_eq_rowSum (m : ℕ) (c : Code54) :
    ∑ c' : Code54, code54WalkCount m c c' = code54RowSum m c := by
  induction m generalizing c with
  | zero => simp [code54WalkCount, code54RowSum]
  | succ m ih =>
    simp only [code54WalkCount, code54RowSum, ← List.sum_toFinset _ (code54Succs_nodup c)]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ ih k

private lemma row_sum_pairedShiftMatrix_three_pow_eq (m : ℕ) (p : PairedWindow 3 3) :
    ∑ q : PairedWindow 3 3, ((pairedShiftMatrix 3 3) ^ m) p q =
      (code54RowSum m (code54Equiv.symm p) : ℤ) := by
  rw [← code54Equiv.apply_symm_apply p, ← code54Equiv.sum_comp]
  simp_rw [code54Equiv.symm_apply_apply, pairedShiftMatrix_three_pow_apply]
  rw [← Nat.cast_sum, sum_code54WalkCount_eq_rowSum]

private lemma trace_pairedShiftMatrix_three_pow_eq (m : ℕ) :
    ((pairedShiftMatrix 3 3) ^ m).trace =
      (((List.finRange 54).map fun i ↦
        code54WalkCount m (fin54ToCode i) (fin54ToCode i)).sum : ℤ) := by
  simp only [Matrix.trace, Matrix.diag_apply, ← code54Equiv.sum_comp,
    pairedShiftMatrix_three_pow_apply, ← fin54EquivCode.sum_comp]
  rw [← Nat.cast_sum]
  have huniv : (Finset.univ : Finset (Fin 54)) = (List.finRange 54).toFinset := by ext i; simp
  rw [huniv, List.sum_toFinset _ (List.nodup_finRange 54)]; rfl

private lemma fin54RowSum_one_le : ∀ i : Fin 54, code54RowSum 1 (fin54ToCode i) ≤ 3 := by decide

private lemma fin54RowSum_three_le : ∀ i : Fin 54, code54RowSum 3 (fin54ToCode i) ≤ 17 := by decide

/-- Every row sum of `pairedShiftMatrix 3 3` is at most `3`. -/
theorem row_sum_pairedShiftMatrix_three_le (p : PairedWindow 3 3) :
    ∑ q : PairedWindow 3 3, pairedShiftMatrix 3 3 p q ≤ 3 := by
  rw [← pow_one (pairedShiftMatrix 3 3), row_sum_pairedShiftMatrix_three_pow_eq]
  have h := fin54RowSum_one_le (fin54EquivCode.symm (code54Equiv.symm p))
  change code54RowSum 1 (fin54EquivCode _) ≤ 3 at h
  rw [fin54EquivCode.apply_symm_apply] at h
  exact_mod_cast h

/-- Every row sum of `(pairedShiftMatrix 3 3) ^ 3` is at most `17`. -/
theorem row_sum_pairedShiftMatrix_three_pow_three_le (p : PairedWindow 3 3) :
    ∑ q : PairedWindow 3 3, ((pairedShiftMatrix 3 3) ^ 3) p q ≤ 17 := by
  rw [row_sum_pairedShiftMatrix_three_pow_eq]
  have h := fin54RowSum_three_le (fin54EquivCode.symm (code54Equiv.symm p))
  change code54RowSum 3 (fin54EquivCode _) ≤ 17 at h
  rw [fin54EquivCode.apply_symm_apply] at h
  exact_mod_cast h

private lemma row_sum_mul_le {α : Type*} [Fintype α] {A B : Matrix α α ℤ} {a b : ℤ}
    (hA0 : ∀ i j, 0 ≤ A i j) (hb : 0 ≤ b)
    (hA : ∀ i, ∑ j, A i j ≤ a) (hB : ∀ i, ∑ j, B i j ≤ b) (i : α) :
    ∑ j, (A * B) i j ≤ a * b := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  calc
    ∑ k, ∑ j, A i k * B k j = ∑ k, A i k * ∑ j, B k j := by simp_rw [← Finset.mul_sum]
    _ ≤ ∑ k, A i k * b := Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hB k) (hA0 i k)
    _ = (∑ k, A i k) * b := (Finset.sum_mul _ _ _).symm
    _ ≤ a * b := mul_le_mul_of_nonneg_right (hA i) hb

private lemma nonneg_and_row_sum_pow_le {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℤ} {c : ℤ} (hM0 : ∀ i j, 0 ≤ M i j) (hc : 0 ≤ c)
    (hM : ∀ i, ∑ j, M i j ≤ c) (t : ℕ) :
    (∀ i j, 0 ≤ (M ^ t) i j) ∧ (∀ i, ∑ j, (M ^ t) i j ≤ c ^ t) := by
  induction t with
  | zero =>
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · by_cases h : i = j
      · subst h; simp
      · simp [Matrix.one_apply_ne h]
    · rw [pow_zero, Finset.sum_eq_single i (fun j _ hj ↦ Matrix.one_apply_ne hj.symm) (by simp),
        Matrix.one_apply_eq, pow_zero]
  | succ t ih =>
    rw [pow_succ, pow_succ]
    exact ⟨fun i j ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih.1 i k) (hM0 k j),
      row_sum_mul_le ih.1 hc ih.2 hM⟩

private lemma trace_pairedSwap_mul_pairedShift_three_pow_nonneg_and_le (m : ℕ) :
    0 ≤ (pairedSwapMatrix 3 3 * (pairedShiftMatrix 3 3) ^ m).trace ∧
      (pairedSwapMatrix 3 3 * (pairedShiftMatrix 3 3) ^ m).trace ≤ 486 * 17 ^ (m / 3) := by
  have hM0 : ∀ p q : PairedWindow 3 3, 0 ≤ pairedShiftMatrix 3 3 p q := fun p q ↦ by
    rw [pairedShiftMatrix_apply]; split_ifs <;> omega
  have hM1 := nonneg_and_row_sum_pow_le hM0 (by omega) row_sum_pairedShiftMatrix_three_le
  have hM3 := nonneg_and_row_sum_pow_le (hM1 3).1 (by omega)
    row_sum_pairedShiftMatrix_three_pow_three_le (m / 3)
  have hrem_le : (3 : ℤ) ^ (m % 3) ≤ 9 := by
    have hlt : m % 3 < 3 := Nat.mod_lt m (by omega)
    interval_cases (m % 3) <;> norm_num
  have hrow : ∀ p : PairedWindow 3 3,
      ∑ q, ((pairedShiftMatrix 3 3) ^ m) p q ≤ 17 ^ (m / 3) * 9 := fun p ↦ by
    have hsplit : (pairedShiftMatrix 3 3) ^ m =
        ((pairedShiftMatrix 3 3) ^ 3) ^ (m / 3) * (pairedShiftMatrix 3 3) ^ (m % 3) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [hsplit]
    exact row_sum_mul_le hM3.1 (by omega) hM3.2
      (fun i ↦ ((hM1 (m % 3)).2 i).trans hrem_le) p
  have htr_eq : (pairedSwapMatrix 3 3 * (pairedShiftMatrix 3 3) ^ m).trace =
      ∑ p : PairedWindow 3 3, ((pairedShiftMatrix 3 3) ^ m) (pairedSwap p) p := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single (pairedSwap p)]
    · simp
    · intro r _ hr; simp [hr.symm]
    · simp
  rw [htr_eq]
  refine ⟨Finset.sum_nonneg fun p _ ↦ (hM1 m).1 (pairedSwap p) p, ?_⟩
  calc
    ∑ p : PairedWindow 3 3, ((pairedShiftMatrix 3 3) ^ m) (pairedSwap p) p
        ≤ ∑ p : PairedWindow 3 3, (17 ^ (m / 3) * 9 : ℤ) :=
          Finset.sum_le_sum fun p _ ↦ (Finset.single_le_sum
            (fun q _ ↦ (hM1 m).1 (pairedSwap p) q) (Finset.mem_univ p)).trans
            (hrow (pairedSwap p))
    _ = 486 * 17 ^ (m / 3) := by
          rw [Finset.sum_const, Finset.card_univ, card_pairedWindow_three_three, nsmul_eq_mul]
          ring

/-- For every `m : ℕ`, `tr(J * M ^ m) ≤ 486 * 17 ^ (m / 3)` at `(k, q) = (3, 3)`. -/
theorem trace_pairedSwap_mul_pairedShift_three_pow_le (m : ℕ) :
    (pairedSwapMatrix 3 3 * (pairedShiftMatrix 3 3) ^ m).trace ≤ 486 * 17 ^ (m / 3) :=
  (trace_pairedSwap_mul_pairedShift_three_pow_nonneg_and_le m).2

/-- For every `m : ℕ`, `|tr(J * M ^ m)| ≤ 486 * 17 ^ (m / 3)` at `(k, q) = (3, 3)`. -/
theorem abs_trace_pairedSwap_mul_pairedShift_three_pow_le (m : ℕ) :
    |(pairedSwapMatrix 3 3 * (pairedShiftMatrix 3 3) ^ m).trace| ≤ 486 * 17 ^ (m / 3) := by
  obtain ⟨h0, hle⟩ := trace_pairedSwap_mul_pairedShift_three_pow_nonneg_and_le m
  rwa [abs_of_nonneg h0]

/-- Exponential growth upper bound for even indices: for all `m ≥ 3`,
`threeColorCount (2 * m) ≤ 486 * 17 ^ (m / 3)`. -/
theorem threeColorCount_two_mul_le {m : ℕ} (hm : 3 ≤ m) :
    threeColorCount (2 * m) ≤ 486 * 17 ^ (m / 3) := by
  rw [threeColorCount_eq_chromaticCount, chromaticCount_two_mul_eq_trace (by omega) hm]
  exact trace_pairedSwap_mul_pairedShift_three_pow_le m

/-- Counterexample to omitting the swap involution at `m = 3`: `tr(M ^ 3) = 0` at `(k, q) = (3, 3)`.
-/
theorem trace_pairedShiftMatrix_three_pow_three :
    ((pairedShiftMatrix 3 3) ^ 3).trace = 0 := by
  rw [trace_pairedShiftMatrix_three_pow_eq]
  exact_mod_cast (by decide :
    ((List.finRange 54).map fun i ↦ code54WalkCount 3 (fin54ToCode i) (fin54ToCode i)).sum = 0)

/-- Counterexample at `m = 4`: `tr(M ^ 4) = 114` at `(k, q) = (3, 3)`. -/
theorem trace_pairedShiftMatrix_three_pow_four :
    ((pairedShiftMatrix 3 3) ^ 4).trace = 114 := by
  rw [trace_pairedShiftMatrix_three_pow_eq]
  exact_mod_cast (by decide :
    ((List.finRange 54).map fun i ↦ code54WalkCount 4 (fin54ToCode i) (fin54ToCode i)).sum = 114)

/-- Counterexample at `m = 4` (`n = 8`): `tr((J * M) ^ 4) = 114` at `(k, q) = (3, 3)`, whereas
`circularChordGraph 8 3` is not `3`-colorable. -/
theorem trace_pairedSwap_mul_pairedShift_three_pow_four :
    ((pairedSwapMatrix 3 3 * pairedShiftMatrix 3 3) ^ 4).trace = 114 := by
  have hcomm : Commute (pairedSwapMatrix 3 3) (pairedShiftMatrix 3 3) :=
    pairedSwapMatrix_comm_pairedShiftMatrix 3 3
  rw [hcomm.mul_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq (pairedSwapMatrix 3 3),
    pairedSwapMatrix_mul_self, one_pow, one_mul]
  exact trace_pairedShiftMatrix_three_pow_four

private lemma chromaticCount_eight_mul_three_two {r : ℕ} (hr : 1 ≤ r) :
    chromaticCount (8 * r) 3 2 = 0 := by
  have hne : NeZero (8 * r) := ⟨by omega⟩
  rw [chromaticCount_def]
  exact (PaperLib.SimpleGraph.not_colorable_iff_eval_chromaticPolynomial_eq_zero
      (q := 2)).mp
    (not_colorable_two_circularChordGraph_of_four_dvd (by omega) ⟨2 * r, by omega⟩)

private lemma chromaticCount_eight_mul_add_two_three_two (r : ℕ) :
    chromaticCount (8 * r + 2) 3 2 = 2 := by
  set n := 8 * r + 2
  have hne : NeZero n := ⟨by omega⟩
  have h10 : (1 : ZMod n) ≠ 0 :=
    natCast_zmod_ne_zero (n := n) (a := 1) (by omega) (by omega)
  obtain ⟨C₀⟩ := circularChordGraph_colorable_two_of_mod_four (n := n) (k := 3)
    (by rw [Nat.ModEq]; omega) (by decide)
  let flipCol (C : (circularChordGraph n 3).Coloring (Fin 2)) :
      (circularChordGraph n 3).Coloring (Fin 2) :=
    Coloring.mk (fun v ↦ ⟨1 - (C v).val, by omega⟩) fun {u v} huv hEq ↦ by
      have hv := congrArg Fin.val hEq; dsimp only at hv
      have := (C u).isLt; have := (C v).isLt
      exact C.valid huv (Fin.ext (by omega))
  have hunique : ∀ C₁ C₂ : (circularChordGraph n 3).Coloring (Fin 2),
      C₁ 0 = C₂ 0 → C₁ = C₂ := by
    intro C₁ C₂ h0
    have hnat : ∀ m : ℕ, C₁ (m : ZMod n) = C₂ (m : ZMod n) := by
      intro m; induction m with
      | zero => simpa using h0
      | succ m ih =>
        have hadj : (circularChordGraph n 3).Adj (m : ZMod n) ((m + 1 : ℕ) : ZMod n) :=
          (circularChordGraph_adj n 3 _ _).mpr
            ⟨by simpa [Nat.cast_add, Nat.cast_one] using zmod_ne_add (m : ZMod n) h10,
              Or.inl (by push_cast; ring)⟩
        have hne1 : (C₁ (m : ZMod n)).val ≠ (C₁ ((m + 1 : ℕ) : ZMod n)).val :=
          fun h ↦ C₁.valid hadj (Fin.ext h)
        have hne2 : (C₂ (m : ZMod n)).val ≠ (C₂ ((m + 1 : ℕ) : ZMod n)).val :=
          fun h ↦ C₂.valid hadj (Fin.ext h)
        have hih := congrArg Fin.val ih
        have := (C₁ ((m + 1 : ℕ) : ZMod n)).isLt; have := (C₂ ((m + 1 : ℕ) : ZMod n)).isLt
        exact Fin.ext (by omega)
    ext v
    rw [← ZMod.natCast_zmod_val v, hnat v.val]
  let heq : (circularChordGraph n 3).Coloring (Fin 2) ≃ Fin 2 :=
    { toFun := fun C ↦ C 0
      invFun := fun c ↦ if c = C₀ 0 then C₀ else flipCol C₀
      left_inv := fun C ↦ hunique _ _ (by
        dsimp only
        split_ifs with hc
        · exact hc.symm
        · apply Fin.ext
          change 1 - (C₀ 0).val = (C 0).val
          have hne_val : (C 0).val ≠ (C₀ 0).val := fun h ↦ hc (Fin.ext h)
          have := (C 0).isLt; have := (C₀ 0).isLt; omega)
      right_inv := fun c ↦ by
        dsimp only
        split_ifs with hc
        · exact hc.symm
        · apply Fin.ext
          change 1 - (C₀ 0).val = c.val
          have hne_val : c.val ≠ (C₀ 0).val := fun h ↦ hc (Fin.ext h)
          have := c.isLt; have := (C₀ 0).isLt; omega }
  rw [chromaticCount_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_congr heq,
    Fintype.card_fin]
  rfl

private lemma trace_aeval_X_mul_eq_zero {d : ℕ} {B : Matrix (Fin d) (Fin d) ℂ}
    (htr : ∀ r : ℕ, 1 ≤ r → (B ^ r).trace = 0) (Q : ℂ[X]) :
    (Polynomial.aeval B (X * Q)).trace = 0 := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, Matrix.trace_add, hp, hq, add_zero]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_succ', map_mul, aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_pow, aeval_X,
      Matrix.trace_smul, htr (k + 1) (by omega), smul_zero]

private lemma multiset_sum_map_eq_count_smul {s : Multiset ℂ} {f : ℂ → ℂ} {μ : ℂ}
    (hf : ∀ ν ∈ s, ν ≠ μ → f ν = 0) :
    (s.map f).sum = s.count μ • f μ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have iht := ih fun ν hν ↦ hf ν (Multiset.mem_cons_of_mem hν)
    by_cases ha : a = μ
    · subst ha
      rw [Multiset.map_cons, Multiset.sum_cons, iht, Multiset.count_cons_self,
        add_smul, one_smul, add_comm]
    · rw [Multiset.map_cons, Multiset.sum_cons, hf a (Multiset.mem_cons_self a t) ha,
        zero_add, iht, Multiset.count_cons_of_ne (Ne.symm ha)]

private lemma multiset_prod_X_sub_C_eq_X_pow {s : Multiset ℂ} (hs : ∀ μ ∈ s, μ = 0) :
    (s.map fun μ ↦ (X : ℂ[X]) - C μ).prod = X ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons,
      hs a (Multiset.mem_cons_self a t), map_zero, sub_zero,
      ih fun μ hμ ↦ hs μ (Multiset.mem_cons_of_mem hμ), pow_succ']

/-- For `(k, q) = (3, 2)`, there is no finite complex matrix `A` such that
`chromaticCount n 3 2 = tr(A ^ n)` for all `n > 6`. -/
theorem not_exists_matrix_trace_pow_eq_chromaticCount_three_two :
    ¬ ∃ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ),
      ∀ n > 6, (chromaticCount n 3 2 : ℂ) = (A ^ n).trace := by
  rintro ⟨d, A, hA⟩
  let B : Matrix (Fin d) (Fin d) ℂ := A ^ 8
  have hBtr : ∀ r : ℕ, 1 ≤ r → (B ^ r).trace = 0 := fun r hr ↦ by
    rw [← pow_mul, ← hA (8 * r) (by omega), chromaticCount_eight_mul_three_two hr, Int.cast_zero]
  have hBs : B.charpoly.Splits := IsAlgClosed.splits B.charpoly
  have hroots_zero : ∀ μ ∈ B.charpoly.roots, μ = 0 := by
    intro μ hμ
    by_contra hμ0
    let S : Finset ℂ := B.charpoly.roots.toFinset.erase μ
    let Q : ℂ[X] := ∏ ν ∈ S, (X - C ν)
    have htr0 : (Polynomial.aeval B (X * Q)).trace = 0 := trace_aeval_X_mul_eq_zero hBtr Q
    rw [Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits hBs (X * Q),
      multiset_sum_map_eq_count_smul (μ := μ)] at htr0
    · rw [nsmul_eq_mul] at htr0
      have hcnt : (B.charpoly.roots.count μ : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Multiset.count_pos.mpr hμ).ne'
      have heval_μ : (X * Q).eval μ ≠ 0 := by
        rw [eval_mul, eval_X, eval_prod]
        refine mul_ne_zero hμ0 (Finset.prod_ne_zero_iff.mpr fun ν hν ↦ ?_)
        rw [eval_sub, eval_X, eval_C, sub_ne_zero]
        exact (Finset.ne_of_mem_erase hν).symm
      exact mul_ne_zero hcnt heval_μ htr0
    · intro ν hν hνμ
      have hνS : ν ∈ S := Finset.mem_erase.mpr ⟨hνμ, Multiset.mem_toFinset.mpr hν⟩
      rw [eval_mul, eval_prod, Finset.prod_eq_zero hνS (by simp), mul_zero]
  obtain ⟨m, hchar⟩ : ∃ m : ℕ, B.charpoly = X ^ m :=
    ⟨B.charpoly.roots.card, (hBs.eq_prod_roots_of_monic B.charpoly_monic).trans
      (multiset_prod_X_sub_C_eq_X_pow hroots_zero)⟩
  have hBpow : B ^ m = 0 := by
    have hch := Matrix.aeval_self_charpoly B
    rwa [hchar, map_pow, aeval_X] at hch
  set r := m + 1
  have hAr : A ^ (8 * r + 2) = 0 := by
    rw [pow_add, pow_mul, show B ^ r = B ^ m * B from pow_succ B m, hBpow, zero_mul, zero_mul]
  have h2 : (2 : ℂ) = 0 := by
    calc
      (2 : ℂ) = (chromaticCount (8 * r + 2) 3 2 : ℂ) := by
        rw [chromaticCount_eight_mul_add_two_three_two]; norm_num
      _ = (A ^ (8 * r + 2)).trace := hA (8 * r + 2) (by omega)
      _ = 0 := by rw [hAr, Matrix.trace_zero]
  norm_num at h2

end BoundsAndCounterexamples

end Papers.arxiv_2509_05845

end

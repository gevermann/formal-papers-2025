module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sela Fried, Toufik Mansour, Mark Shattuck,
   "Counting k-ary words by number of adjacency differences of a prescribed size",
   arXiv:2504.03013, https://arxiv.org/abs/2504.03013. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03013.WordDefs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Rat.Cast.Defs

/-!
# Combinatorial Proof of the Alternative Word Recurrence (Section 6)

This module formalizes the combinatorial proof of the alternative recurrence `\eqref{analtrec}`
from Section 6 of `main.tex` (`arXiv:2504.03013`), via:
- words ending in an arithmetic progression `EndsWithArithProg` ($\mathcal{A}_n^{(j)}$) and the
  appending bijection `endsWithArithProgEquiv`;
- the modified weight `wordWeightJ` (`\eqref{wghtj}`) and the weighted identity `\eqref{wghtje2}`;
- valid `{1, -1, q}` weightings `ValidWeighting` and the leftmost `1 ↔ -1` pairing involution
  `validWeightingInvolution` establishing `\eqref{wghtje3}`;
- deduction of `\eqref{analtrec}` over any field for `q ≠ 0` and lifting via `ℤ[X]` to any
  commutative ring `R`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_03013

open scoped Polynomial

/-! ## Combinatorial proof of `\eqref{analtrec}` -/

/-- A $k$-ary word `w` of length `n` belongs to $\mathcal{A}_n^{(j)}$ if `j + 1 ≤ n` and its
final `j + 1` letters form an arithmetic progression with common difference `s`. -/
def EndsWithArithProg (s j : ℕ) {k n : ℕ} (w : Word k n) : Prop :=
  ∃ h : j + 1 ≤ n,
    ∀ t : Fin j,
      (w ⟨n - 1 - t.1, by omega⟩ : ℕ) = (w ⟨n - 2 - t.1, by omega⟩ : ℕ) + s

theorem endsWithArithProg_def (s j : ℕ) {k n : ℕ} (w : Word k n) :
    EndsWithArithProg s j w =
      (∃ h : j + 1 ≤ n,
        ∀ t : Fin j,
          (w ⟨n - 1 - t.1, by omega⟩ : ℕ) = (w ⟨n - 2 - t.1, by omega⟩ : ℕ) + s) :=
  (rfl)

instance (s j k n : ℕ) : DecidablePred (@EndsWithArithProg s j k n) := fun w ↦
  decidable_of_iff
    (∃ h : j + 1 ≤ n,
      ∀ t : Fin j,
        (w ⟨n - 1 - t.1, by omega⟩ : ℕ) = (w ⟨n - 2 - t.1, by omega⟩ : ℕ) + s)
    (by rw [endsWithArithProg_def])

theorem endsWithArithProg_zero_iff (s : ℕ) {k n : ℕ} (w : Word k n) :
    EndsWithArithProg s 0 w ↔ 1 ≤ n := by
  rw [endsWithArithProg_def]
  simp

theorem EndsWithArithProg.le_len {s j k n : ℕ} {w : Word k n}
    (h : EndsWithArithProg s j w) : j + 1 ≤ n :=
  h.1

theorem EndsWithArithProg.of_le {s j₁ j₂ k n : ℕ} {w : Word k n} (hle : j₁ ≤ j₂)
    (h : EndsWithArithProg s j₂ w) : EndsWithArithProg s j₁ w := by
  rw [endsWithArithProg_def] at h ⊢
  obtain ⟨hn, hstep⟩ := h
  exact ⟨by omega, fun t ↦ hstep ⟨t.1, by omega⟩⟩

theorem EndsWithArithProg.of_succ {s j k n : ℕ} {w : Word k n}
    (h : EndsWithArithProg s (j + 1) w) : EndsWithArithProg s j w :=
  h.of_le (Nat.le_succ j)

theorem EndsWithArithProg.val_sub_add {s j k n : ℕ} {w : Word k n}
    (h : EndsWithArithProg s j w) :
    ∀ m ≤ j,
      (w ⟨n - 1, by have := h.le_len; omega⟩ : ℕ) =
        (w ⟨n - 1 - m, by have := h.le_len; omega⟩ : ℕ) + m * s := by
  obtain ⟨hn, hstep⟩ := h
  intro m hm
  induction m with
  | zero => simp
  | succ r ih =>
    have hs := hstep ⟨r, by omega⟩
    dsimp only at hs
    have hr := ih (by omega)
    have h1 : n - 1 - (r + 1) = n - 2 - r := by omega
    have h2 : (r + 1) * s = r * s + s := by ring
    simp only [h1]
    omega

theorem EndsWithArithProg.val_eq {s j k n : ℕ} {w : Word k n}
    (h : EndsWithArithProg s j w) {i : ℕ} (hi1 : n - j - 1 ≤ i) (hi2 : i < n) :
    (w ⟨i, hi2⟩ : ℕ) =
      (w ⟨n - j - 1, by have := h.le_len; omega⟩ : ℕ) +
        (i - (n - j - 1)) * s := by
  have hn := h.le_len
  have h1 := h.val_sub_add j le_rfl
  have h2 := h.val_sub_add (n - 1 - i) (by omega)
  have hidx1 : (⟨n - 1 - j, by omega⟩ : Fin n) = ⟨n - j - 1, by omega⟩ := by
    ext; simp only; omega
  have hidx2 : (⟨n - 1 - (n - 1 - i), by omega⟩ : Fin n) = ⟨i, hi2⟩ := by
    ext; simp only; omega
  rw [hidx1] at h1
  rw [hidx2] at h2
  have hmul : j * s = (n - 1 - i) * s + (i - (n - j - 1)) * s := by
    rw [← Nat.add_mul]
    congr 1
    omega
  omega

theorem not_endsWithArithProg_of_mul_ge {s j k n : ℕ} (hjk : k ≤ j * s) (w : Word k n) :
    ¬ EndsWithArithProg s j w := by
  intro h
  have hn := h.le_len
  have hval := h.val_sub_add j le_rfl
  have hlt : (w ⟨n - 1, by omega⟩ : ℕ) < k := (w _).isLt
  omega

theorem EndsWithArithProg.le_ascDiffCount {s j k n : ℕ} {w : Word k n}
    (h : EndsWithArithProg s j w) : j ≤ ascDiffCount s w := by
  obtain ⟨hn, hstep⟩ := h
  rw [ascDiffCount_def]
  have hsub :
      (Finset.univ.image fun t : Fin j ↦ (⟨n - 2 - t.1, by omega⟩ : Fin (n - 1))) ⊆
        Finset.univ.filter (fun i : Fin (n - 1) ↦
          (w ⟨i.1 + 1, by omega⟩ : ℕ) = (w ⟨i.1, by omega⟩ : ℕ) + s) := by
    intro i hi
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hi
    obtain ⟨t, rfl⟩ := hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hidx : (⟨n - 2 - t.1 + 1, by omega⟩ : Fin n) = ⟨n - 1 - t.1, by omega⟩ := by
      ext; simp only; omega
    rw [hidx]
    exact hstep t
  have hinj : Function.Injective (fun t : Fin j ↦ (⟨n - 2 - t.1, by omega⟩ : Fin (n - 1))) := by
    intro a b hab
    have hval : n - 2 - a.1 = n - 2 - b.1 := congrArg Fin.val hab
    ext; omega
  calc
    j = (Finset.univ : Finset (Fin j)).card := (Finset.card_fin j).symm
    _ = (Finset.univ.image fun t : Fin j ↦ (⟨n - 2 - t.1, by omega⟩ : Fin (n - 1))).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- Standard word weight $\mathrm{wght}(w) = q^{\mu(w)}$ over a field $K$. -/
def wordWeight {K : Type*} [Field K] (s : ℕ) (q : K) {k n : ℕ} (w : Word k n) : K :=
  q ^ ascDiffCount s w

theorem wordWeight_def {K : Type*} [Field K] (s : ℕ) (q : K) {k n : ℕ} (w : Word k n) :
    wordWeight s q w = q ^ ascDiffCount s w :=
  (rfl)

/-- Modified weight $\mathrm{wght}_j(w)$ from `\eqref{wghtj}`: divides `wordWeight s q w` by
$q^{j+1}$ on $\mathcal{A}_n^{(j+1)}$, by $q^j$ on $\mathcal{A}_n^{(j)} \setminus
\mathcal{A}_n^{(j+1)}$, and leaves it unchanged otherwise. -/
def wordWeightJ {K : Type*} [Field K] (s j : ℕ) (q : K) {k n : ℕ} (w : Word k n) : K :=
  if EndsWithArithProg s (j + 1) w then wordWeight s q w / q ^ (j + 1)
  else if EndsWithArithProg s j w then wordWeight s q w / q ^ j
  else wordWeight s q w

theorem wordWeightJ_def {K : Type*} [Field K] (s j : ℕ) (q : K) {k n : ℕ} (w : Word k n) :
    wordWeightJ s j q w =
      if EndsWithArithProg s (j + 1) w then wordWeight s q w / q ^ (j + 1)
      else if EndsWithArithProg s j w then wordWeight s q w / q ^ j
      else wordWeight s q w :=
  (rfl)

/-- Appending $u, u + s, \dots, u + js$ to a word $\rho' \in \mathcal{A}_{n-j-1}$ gives a
bijection between $\mathcal{A}_n^{(j)}$ and $\mathcal{A}_{n-j-1} \times \mathrm{Fin}(k - js)$. -/
def endsWithArithProgEquiv (s j k n : ℕ) (hn : j + 1 ≤ n) :
    { w : Word k n // EndsWithArithProg s j w } ≃ Word k (n - j - 1) × Fin (k - j * s) where
  toFun w :=
    (fun i ↦ w.1 ⟨i.1, by omega⟩,
      ⟨(w.1 ⟨n - j - 1, by omega⟩ : ℕ), by
        have hval := w.2.val_sub_add j le_rfl
        have hidx : (⟨n - 1 - j, by omega⟩ : Fin n) = ⟨n - j - 1, by omega⟩ := by
          ext; simp only; omega
        rw [hidx] at hval
        have hlt : (w.1 ⟨n - 1, by omega⟩ : ℕ) < k := (w.1 _).isLt
        omega⟩)
  invFun p :=
    ⟨fun i ↦
        if h : i.1 < n - j - 1 then p.1 ⟨i.1, h⟩
        else ⟨p.2.1 + (i.1 - (n - j - 1)) * s, by
          have h1 : i.1 - (n - j - 1) ≤ j := by omega
          have h2 : (i.1 - (n - j - 1)) * s ≤ j * s := Nat.mul_le_mul_right s h1
          have h3 : p.2.1 < k - j * s := p.2.isLt
          omega⟩,
      by
        rw [endsWithArithProg_def]
        refine ⟨hn, fun t ↦ ?_⟩
        have hnot1 : ¬ (n - 1 - t.1 < n - j - 1) := by omega
        have hnot2 : ¬ (n - 2 - t.1 < n - j - 1) := by omega
        simp only [hnot1, hnot2, ↓reduceDIte]
        have hstep : n - 1 - t.1 - (n - j - 1) = (n - 2 - t.1 - (n - j - 1)) + 1 := by omega
        rw [hstep, Nat.add_mul, one_mul, Nat.add_assoc]⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    dsimp only
    split_ifs with h
    · rfl
    · apply Fin.ext
      exact (w.2.val_eq (by omega) i.isLt).symm
  right_inv p := by
    ext i
    · dsimp only
      simp [i.isLt]
    · dsimp only
      simp

private theorem endsWithArithProg_succ_iff_boundary {s j k n : ℕ} (hn : j + 1 ≤ n)
    (w : { w : Word k n // EndsWithArithProg s j w }) :
    EndsWithArithProg s (j + 1) w.1 ↔
      ∃ h : j + 2 ≤ n,
        (w.1 ⟨n - j - 1, by omega⟩ : ℕ) = (w.1 ⟨n - j - 2, by omega⟩ : ℕ) + s := by
  constructor
  · intro h
    rw [endsWithArithProg_def] at h
    refine ⟨h.1, ?_⟩
    have ht := h.2 ⟨j, Nat.lt_succ_self j⟩
    have h1 : (⟨n - 1 - j, by omega⟩ : Fin n) = ⟨n - j - 1, by omega⟩ := by ext; simp only; omega
    have h2 : (⟨n - 2 - j, by omega⟩ : Fin n) = ⟨n - j - 2, by omega⟩ := by ext; simp only; omega
    rwa [h1, h2] at ht
  · rintro ⟨h2, hbd⟩
    have hw := w.2
    rw [endsWithArithProg_def] at hw ⊢
    refine ⟨h2, fun t ↦ ?_⟩
    by_cases ht : t.1 < j
    · exact hw.2 ⟨t.1, ht⟩
    · have hteq : t.1 = j := by omega
      have h1 : (⟨n - 1 - t.1, by omega⟩ : Fin n) = ⟨n - j - 1, by omega⟩ := by
        ext; simp only; omega
      have h2' : (⟨n - 2 - t.1, by omega⟩ : Fin n) = ⟨n - j - 2, by omega⟩ := by
        ext; simp only; omega
      rw [h1, h2']
      exact hbd

theorem ascDiffCount_of_endsWithArithProg {s j k n : ℕ} (hn : j + 1 ≤ n)
    (w : { w : Word k n // EndsWithArithProg s j w }) :
    ascDiffCount s w.1 =
      ascDiffCount s (endsWithArithProgEquiv s j k n hn w).1 +
        j + if EndsWithArithProg s (j + 1) w.1 then 1 else 0 := by
  classical
  let ρ' : Word k (n - j - 1) := (endsWithArithProgEquiv s j k n hn w).1
  let P : Fin (n - 1) → Prop := fun i ↦
    (w.1 ⟨i.1 + 1, by omega⟩ : ℕ) = (w.1 ⟨i.1, by omega⟩ : ℕ) + s
  have hsplit : (Finset.univ.filter P).card =
      (Finset.univ.filter fun i : Fin (n - 1) ↦ P i ∧ i.1 < n - j - 2).card +
      (Finset.univ.filter fun i : Fin (n - 1) ↦ P i ∧ n - j - 2 ≤ i.1 ∧ i.1 < n - j - 1).card +
      (Finset.univ.filter fun i : Fin (n - 1) ↦ P i ∧ n - j - 1 ≤ i.1).card := by
    have h12 : Disjoint
        (Finset.univ.filter fun i : Fin (n - 1) ↦ P i ∧ i.1 < n - j - 2)
        (Finset.univ.filter fun i : Fin (n - 1) ↦ P i ∧ n - j - 2 ≤ i.1 ∧ i.1 < n - j - 1) :=
      Finset.disjoint_filter.mpr fun _ _ ha hb ↦ by omega
    have h123 : Disjoint
        ((Finset.univ.filter fun i : Fin (n - 1) ↦ P i ∧ i.1 < n - j - 2) ∪
          (Finset.univ.filter fun i : Fin (n - 1) ↦ P i ∧ n - j - 2 ≤ i.1 ∧ i.1 < n - j - 1))
        (Finset.univ.filter fun i : Fin (n - 1) ↦ P i ∧ n - j - 1 ≤ i.1) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      rcases hi1 with ha | hb <;> omega
    rw [← Finset.card_union_of_disjoint h12, ← Finset.card_union_of_disjoint h123]
    congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hP
      by_cases h1 : i.1 < n - j - 2
      · exact Or.inl (Or.inl ⟨hP, h1⟩)
      · by_cases h2 : i.1 < n - j - 1
        · exact Or.inl (Or.inr ⟨hP, by omega, h2⟩)
        · exact Or.inr ⟨hP, by omega⟩
    · rintro ((⟨hP, _⟩ | ⟨hP, _⟩) | ⟨hP, _⟩) <;> exact hP
  have hpart1 : (Finset.univ.filter fun i : Fin (n - 1) ↦ P i ∧ i.1 < n - j - 2).card =
      ascDiffCount s ρ' := by
    rw [ascDiffCount_def]
    refine Finset.card_bij (fun i hi ↦ ⟨i.1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩)
      (fun i hi ↦ ?_) (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj heq)) (fun i hi ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hi ⊢
      exact hi.1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨i.1, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
      exact ⟨hi, by omega⟩
  have hpart3 : (Finset.univ.filter fun i : Fin (n - 1) ↦ P i ∧ n - j - 1 ≤ i.1).card = j := by
    have hhw := w.2
    rw [endsWithArithProg_def] at hhw
    conv_rhs => rw [← Finset.card_fin j]
    refine (Finset.card_bij (fun t _ ↦ (⟨n - 2 - t.1, by omega⟩ : Fin (n - 1)))
      (fun t _ ↦ ?_) (fun a _ b _ heq ↦ ?_) (fun i hi ↦ ?_)).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
      refine ⟨?_, by omega⟩
      have hidx : (⟨n - 2 - t.1 + 1, by omega⟩ : Fin n) = ⟨n - 1 - t.1, by omega⟩ := by
        ext; simp only; omega
      rw [hidx]
      exact hhw.2 t
    · have hval : n - 2 - a.1 = n - 2 - b.1 := congrArg Fin.val heq
      ext; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨n - 2 - i.1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext; simp only; omega
  have hpart2 :
      (Finset.univ.filter fun i : Fin (n - 1) ↦ P i ∧ n - j - 2 ≤ i.1 ∧ i.1 < n - j - 1).card =
        if EndsWithArithProg s (j + 1) w.1 then 1 else 0 := by
    by_cases hsucc : EndsWithArithProg s (j + 1) w.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsucc h)]
      obtain ⟨h2, heq⟩ := (endsWithArithProg_succ_iff_boundary hn w).mp hsucc
      have hsing :
          (Finset.univ.filter fun i : Fin (n - 1) ↦ P i ∧ n - j - 2 ≤ i.1 ∧ i.1 < n - j - 1) =
            {⟨n - j - 2, by omega⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        constructor
        · intro hi; omega
        · intro hi
          refine ⟨?_, by omega, by omega⟩
          have h1 : (⟨i.1 + 1, by omega⟩ : Fin n) = ⟨n - j - 1, by omega⟩ := by
            ext; simp only; omega
          have h2' : (⟨i.1, by omega⟩ : Fin n) = ⟨n - j - 2, by omega⟩ := by
            ext; simp only; omega
          simp only [P, h1, h2']
          exact heq
      rw [hsing, Finset.card_singleton]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsucc),
        Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hi
      apply hsucc
      rw [endsWithArithProg_succ_iff_boundary hn w]
      refine ⟨by omega, ?_⟩
      have h1 : (⟨i.1 + 1, by omega⟩ : Fin n) = ⟨n - j - 1, by omega⟩ := by
        ext; simp only; omega
      have h2' : (⟨i.1, by omega⟩ : Fin n) = ⟨n - j - 2, by omega⟩ := by
        ext; simp only; omega
      have hP := hi.1
      simp only [P, h1, h2'] at hP
      exact hP
  rw [ascDiffCount_def]
  change (Finset.univ.filter P).card = _
  rw [hsplit, hpart1, hpart2, hpart3, add_right_comm]

/-- Equation `\eqref{wghtje2}` (Section 6): summing `wordWeightJ s j q` over $\mathcal{A}_n^{(j)}$
yields $(k - js) a_{n - j - 1}(q)$ via the appending bijection `endsWithArithProgEquiv`. -/
theorem sum_wordWeightJ_endsWithArithProg {K : Type*} [Field K] {k s j n : ℕ}
    (hn : j + 1 ≤ n) {q : K} (hq : q ≠ 0) :
    (∑ w ∈ (Finset.univ : Finset (Word k n)).filter (EndsWithArithProg s j),
      wordWeightJ s j q w) =
      ((k - j * s : ℕ) : K) * wordAscPoly K k s (n - j - 1) q := by
  have hsub :
      (∑ w ∈ (Finset.univ : Finset (Word k n)).filter (EndsWithArithProg s j),
        wordWeightJ s j q w) =
      ∑ w : { w : Word k n // EndsWithArithProg s j w }, wordWeightJ s j q w.1 :=
    Finset.sum_subtype ((Finset.univ : Finset (Word k n)).filter (EndsWithArithProg s j))
      (fun _ ↦ by simp) (wordWeightJ s j q)
  rw [hsub]
  have heq : (∑ w : { w : Word k n // EndsWithArithProg s j w }, wordWeightJ s j q w.1) =
      ∑ p : Word k (n - j - 1) × Fin (k - j * s), q ^ ascDiffCount s p.1 := by
    refine Fintype.sum_equiv (endsWithArithProgEquiv s j k n hn) _ _ fun w ↦ ?_
    rw [wordWeightJ_def, wordWeight_def, ascDiffCount_of_endsWithArithProg hn w]
    by_cases hsucc : EndsWithArithProg s (j + 1) w.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsucc h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hsucc h), pow_add, pow_add, pow_one, mul_assoc,
        ← pow_succ, mul_div_cancel_right₀ _ (pow_ne_zero _ hq)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsucc),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hsucc),
        ite_eq_left_iff.mpr (fun h ↦ absurd w.2 h), add_zero, pow_add,
        mul_div_cancel_right₀ _ (pow_ne_zero _ hq)]
  rw [heq, Fintype.sum_prod_type_right]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, wordAscPoly_def]

/-- Alphabet of the three weight assignments $\{1, -1, q\}$ used in the combinatorial proof of
`\eqref{wghtje3}`. -/
inductive WeightSym : Type
  | one
  | negOne
  | qSym
  deriving DecidableEq

instance : Fintype WeightSym where
  elems := {.one, .negOne, .qSym}
  complete x := by cases x <;> simp

/-- A valid $\{1, -1, q\}$ weight assignment on the final `ℓ` adjacencies of a word in
$\mathcal{A}_n^{(\ell)} \setminus \mathcal{A}_n^{(\ell + 1)}$: (i) at most one weight of `1` is
used, and (ii) every adjacency prior to a weight of `1` receives `q`. -/
abbrev ValidWeighting (ℓ : ℕ) : Type :=
  { f : Fin ℓ → WeightSym //
    (∀ a b : Fin ℓ, f a = .one → f b = .one → a = b) ∧
    (∀ a b : Fin ℓ, f b = .one → a < b → f a = .qSym) }

/-- Ring value of a `WeightSym` for parameter `q`. -/
def weightSymVal {R : Type*} [Ring R] (q : R) : WeightSym → R
  | .one => 1
  | .negOne => -1
  | .qSym => q

/-- Product weight of a valid weighting on `Fin ℓ`. -/
def validWeightingVal {R : Type*} [CommRing R] {ℓ : ℕ} (q : R) (f : ValidWeighting ℓ) : R :=
  ∏ i : Fin ℓ, weightSymVal q (f.1 i)

/-- The unique all-$q$ valid weighting on `Fin ℓ`. -/
def allQWeighting (ℓ : ℕ) : ValidWeighting ℓ :=
  ⟨fun _ ↦ .qSym, ⟨fun _ _ h _ ↦ (by cases h), fun _ _ h _ ↦ (by cases h)⟩⟩

private def leftmostNonQ {ℓ : ℕ} (f : Fin ℓ → WeightSym) : Option (Fin ℓ) :=
  let S := Finset.univ.filter fun i : Fin ℓ ↦ f i ≠ .qSym
  if h : S.Nonempty then some (S.min' h) else none

private theorem leftmostNonQ_eq_none_iff {ℓ : ℕ} (f : Fin ℓ → WeightSym) :
    leftmostNonQ f = none ↔ ∀ i : Fin ℓ, f i = .qSym := by
  dsimp only [leftmostNonQ]
  split_ifs with h
  · simp only [false_iff, not_forall]
    obtain ⟨i, hi⟩ := h
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  · simp only [true_iff]
    simp only [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff, Finset.mem_univ,
      true_implies, not_not] at h
    exact h

private theorem leftmostNonQ_eq_some_iff {ℓ : ℕ} (f : Fin ℓ → WeightSym) (i : Fin ℓ) :
    leftmostNonQ f = some i ↔ f i ≠ .qSym ∧ ∀ a : Fin ℓ, a < i → f a = .qSym := by
  dsimp only [leftmostNonQ]
  set S := Finset.univ.filter fun j : Fin ℓ ↦ f j ≠ .qSym
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      refine ⟨(Finset.mem_filter.mp (Finset.min'_mem S h)).2, fun a ha ↦ ?_⟩
      by_contra hne
      have hle := Finset.min'_le S a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)
      exact not_lt_of_ge hle ha
    · rintro ⟨hi, hlt⟩
      refine le_antisymm (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)) ?_
      by_contra hgt
      have hmem := Finset.min'_mem S h
      exact (Finset.mem_filter.mp hmem).2 (hlt _ (lt_of_not_ge hgt))
  · simp only [false_iff, not_and]
    exact fun hi _ ↦ h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

private def flipOneNeg : WeightSym → WeightSym
  | .one => .negOne
  | .negOne => .one
  | .qSym => .qSym

/-- Sign-reversing involution on `ValidWeighting ℓ` flipping the leftmost adjacency assigned `1` or
`-1` to the other option, fixing only `allQWeighting ℓ`. -/
def validWeightingInvolution {ℓ : ℕ} (f : ValidWeighting ℓ) : ValidWeighting ℓ :=
  match hm : leftmostNonQ f.1 with
  | none => f
  | some i =>
    ⟨Function.update f.1 i (flipOneNeg (f.1 i)), by
      have hi := (leftmostNonQ_eq_some_iff f.1 i).mp hm
      have hcase : f.1 i = .one ∨ f.1 i = .negOne := by
        cases hfi : f.1 i with
        | one => exact Or.inl rfl
        | negOne => exact Or.inr rfl
        | qSym => exact absurd hfi hi.1
      rcases hcase with hone | hneg
      · have hno_one : ∀ a : Fin ℓ, Function.update f.1 i (flipOneNeg (f.1 i)) a ≠ .one := by
          intro a
          by_cases ha : a = i
          · subst ha; simp [hone, flipOneNeg]
          · rw [Function.update_of_ne ha]
            intro hfa
            exact ha (f.2.1 a i hfa hone)
        exact ⟨fun a _ ha _ ↦ absurd ha (hno_one a), fun _ b hb _ ↦ absurd hb (hno_one b)⟩
      · have hno_one_orig : ∀ b : Fin ℓ, f.1 b ≠ .one := by
          intro b hb
          by_cases hbi : b = i
          · subst hbi; rw [hneg] at hb; cases hb
          · rcases lt_or_gt_of_ne hbi with hlt | hgt
            · have := hi.2 b hlt; rw [this] at hb; cases hb
            · have := f.2.2 i b hb hgt; rw [this] at hneg; cases hneg
        have honly_i : ∀ a : Fin ℓ, Function.update f.1 i (flipOneNeg (f.1 i)) a = .one →
            a = i := by
          intro a ha
          by_contra hne
          rw [Function.update_of_ne hne] at ha
          exact hno_one_orig a ha
        refine ⟨fun a b ha hb ↦ (honly_i a ha).trans (honly_i b hb).symm, fun a b hb hab ↦ ?_⟩
        have hbi : b = i := honly_i b hb
        subst hbi
        rw [Function.update_of_ne (ne_of_lt hab)]
        exact hi.2 a hab⟩

private theorem validWeightingInvolution_of_none {ℓ : ℕ} {f : ValidWeighting ℓ}
    (hm : leftmostNonQ f.1 = none) : validWeightingInvolution f = f := by
  dsimp only [validWeightingInvolution]
  split
  · rfl
  · rename_i h; rw [hm] at h; cases h

private theorem validWeightingInvolution_val_of_some {ℓ : ℕ} {f : ValidWeighting ℓ} {i : Fin ℓ}
    (hm : leftmostNonQ f.1 = some i) :
    (validWeightingInvolution f).1 = Function.update f.1 i (flipOneNeg (f.1 i)) := by
  dsimp only [validWeightingInvolution]
  split
  · rename_i h; rw [hm] at h; cases h
  · rename_i j h; rw [hm] at h; cases h; rfl

private theorem validWeightingInvolution_leftmost {ℓ : ℕ} (f : ValidWeighting ℓ) (i : Fin ℓ)
    (hm : leftmostNonQ f.1 = some i) :
    leftmostNonQ (validWeightingInvolution f).1 = some i := by
  have hi := (leftmostNonQ_eq_some_iff f.1 i).mp hm
  rw [validWeightingInvolution_val_of_some hm, leftmostNonQ_eq_some_iff]
  refine ⟨?_, fun a ha ↦ ?_⟩
  · rw [Function.update_self]
    cases hfi : f.1 i with
    | one => simp [flipOneNeg]
    | negOne => simp [flipOneNeg]
    | qSym => exact absurd hfi hi.1
  · rw [Function.update_of_ne (ne_of_lt ha)]
    exact hi.2 a ha

theorem validWeightingInvolution_involutive (ℓ : ℕ) :
    Function.Involutive (@validWeightingInvolution ℓ) := by
  intro f
  cases hm : leftmostNonQ f.1 with
  | none =>
    rw [validWeightingInvolution_of_none hm, validWeightingInvolution_of_none hm]
  | some i =>
    have hm' := validWeightingInvolution_leftmost f i hm
    apply Subtype.ext
    funext a
    rw [validWeightingInvolution_val_of_some hm', validWeightingInvolution_val_of_some hm]
    by_cases ha : a = i
    · subst ha
      simp only [Function.update_self]
      cases f.1 a <;> rfl
    · simp [Function.update_of_ne ha]

theorem validWeightingInvolution_eq_self_iff {ℓ : ℕ} (f : ValidWeighting ℓ) :
    validWeightingInvolution f = f ↔ f = allQWeighting ℓ := by
  constructor
  · intro hf
    cases hm : leftmostNonQ f.1 with
    | none =>
      apply Subtype.ext
      funext i
      exact (leftmostNonQ_eq_none_iff f.1).mp hm i
    | some i =>
      have hi := (leftmostNonQ_eq_some_iff f.1 i).mp hm
      have hval := congrArg (fun g : ValidWeighting ℓ ↦ g.1 i) hf
      rw [validWeightingInvolution_val_of_some hm, Function.update_self] at hval
      cases hfi : f.1 i with
      | one => rw [hfi] at hval; cases hval
      | negOne => rw [hfi] at hval; cases hval
      | qSym => exact absurd hfi hi.1
  · rintro rfl
    exact validWeightingInvolution_of_none ((leftmostNonQ_eq_none_iff _).mpr fun _ ↦ rfl)

theorem validWeightingVal_involution_of_ne {R : Type*} [CommRing R] {ℓ : ℕ} (q : R)
    {f : ValidWeighting ℓ} (hf : f ≠ allQWeighting ℓ) :
    validWeightingVal q (validWeightingInvolution f) = -validWeightingVal q f := by
  cases hm : leftmostNonQ f.1 with
  | none =>
    exfalso
    apply hf
    apply Subtype.ext
    funext i
    exact (leftmostNonQ_eq_none_iff f.1).mp hm i
  | some i =>
    have hi := (leftmostNonQ_eq_some_iff f.1 i).mp hm
    rw [validWeightingVal, validWeightingVal, validWeightingInvolution_val_of_some hm,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest :
        (∏ a ∈ Finset.univ.erase i,
          weightSymVal q (Function.update f.1 i (flipOneNeg (f.1 i)) a)) =
        ∏ a ∈ Finset.univ.erase i, weightSymVal q (f.1 a) :=
      Finset.prod_congr rfl fun a ha ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
    rw [hrest, Function.update_self]
    have hflip : weightSymVal q (flipOneNeg (f.1 i)) = -weightSymVal q (f.1 i) := by
      cases hfi : f.1 i with
      | one => simp [flipOneNeg, weightSymVal]
      | negOne => simp [flipOneNeg, weightSymVal]
      | qSym => exact absurd hfi hi.1
    rw [hflip, neg_mul]

/-- The pairing involution reduces the sum of `validWeightingVal q` over all `ValidWeighting ℓ` to
its unique fixed point `allQWeighting ℓ` of weight $q^\ell$. -/
theorem sum_validWeightingVal {R : Type*} [CommRing R] (ℓ : ℕ) (q : R) :
    (∑ f : ValidWeighting ℓ, validWeightingVal q f) = q ^ ℓ := by
  have hsum_fixed :
      (∑ f : ValidWeighting ℓ, validWeightingVal q f) =
        validWeightingVal q (allQWeighting ℓ) +
        ∑ f ∈ Finset.univ.erase (allQWeighting ℓ), validWeightingVal q f := by
    rw [Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (allQWeighting ℓ))]
  have hrest_zero :
      (∑ f ∈ Finset.univ.erase (allQWeighting ℓ), validWeightingVal q f) = 0 := by
    refine Finset.sum_involution (fun f _ ↦ validWeightingInvolution f) ?_ ?_ ?_ ?_
    · intro f hf
      rw [validWeightingVal_involution_of_ne q (Finset.ne_of_mem_erase hf), add_neg_cancel]
    · intro f hf _ heq
      exact Finset.ne_of_mem_erase hf ((validWeightingInvolution_eq_self_iff f).mp heq)
    · intro f hf
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hf ⊢
      intro heq
      apply hf
      have := congrArg validWeightingInvolution heq
      rw [validWeightingInvolution_involutive ℓ,
        (validWeightingInvolution_eq_self_iff (allQWeighting ℓ)).mpr rfl] at this
      exact this
    · intro f _
      exact validWeightingInvolution_involutive ℓ f
  rw [hsum_fixed, hrest_zero, add_zero, validWeightingVal]
  simp [allQWeighting, weightSymVal]

/-- Decomposition of `ValidWeighting ℓ` by the index `j ∈ {0, ..., ℓ}` of the term in
`\eqref{wghtje3}`: for `j < ℓ`, the unique `1` sits at position `ℓ - 1 - j`, preceded by `q`'s and
followed by `j` arbitrary `{q, -1}` weights; for `j = ℓ`, no `1` occurs and all `ℓ` positions carry
arbitrary `{q, -1}` weights. -/
private def findOne {ℓ : ℕ} (f : Fin ℓ → WeightSym) : Option (Fin ℓ) :=
  let S := Finset.univ.filter fun p : Fin ℓ ↦ f p = .one
  if h : S.Nonempty then some (S.min' h) else none

private theorem findOne_eq_some_iff {ℓ : ℕ} (f : ValidWeighting ℓ) (p : Fin ℓ) :
    findOne f.1 = some p ↔ f.1 p = .one := by
  dsimp only [findOne]
  set S := Finset.univ.filter fun q : Fin ℓ ↦ f.1 q = .one
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      exact (Finset.mem_filter.mp (Finset.min'_mem S h)).2
    · intro hp
      exact f.2.1 _ p (Finset.mem_filter.mp (Finset.min'_mem S h)).2 hp
  · simp only [false_iff]
    intro hp
    exact h ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩

private theorem findOne_eq_none_iff {ℓ : ℕ} (f : ValidWeighting ℓ) :
    findOne f.1 = none ↔ ∀ p : Fin ℓ, f.1 p ≠ .one := by
  cases h : findOne f.1 with
  | none =>
    simp only [true_iff]
    intro p hp
    have := (findOne_eq_some_iff f p).mpr hp
    rw [h] at this
    cases this
  | some p =>
    simp only [reduceCtorEq, false_iff, not_forall, not_not]
    exact ⟨p, (findOne_eq_some_iff f p).mp h⟩

private def sectorInvFun (ℓ : ℕ) (s : (j : Fin (ℓ + 1)) × (Fin j.1 → Bool)) :
    ValidWeighting ℓ :=
  if h : s.1.1 < ℓ then
    ⟨fun i ↦
      if h1 : i.1 < ℓ - 1 - s.1.1 then .qSym
      else if h2 : i.1 = ℓ - 1 - s.1.1 then .one
      else if s.2 ⟨i.1 - (ℓ - s.1.1), by omega⟩ then .qSym else .negOne,
      by
        constructor
        · intro a b ha hb
          dsimp only at ha hb
          have ha' : a.1 = ℓ - 1 - s.1.1 := by
            by_contra hne
            split_ifs at ha
          have hb' : b.1 = ℓ - 1 - s.1.1 := by
            by_contra hne
            split_ifs at hb
          exact Fin.ext (ha'.trans hb'.symm)
        · intro a b hb hab
          dsimp only at hb ⊢
          have hb' : b.1 = ℓ - 1 - s.1.1 := by
            by_contra hne
            split_ifs at hb
          have ha' : a.1 < ℓ - 1 - s.1.1 := by omega
          simp [ha']⟩
  else
    ⟨fun i ↦ if s.2 ⟨i.1, by omega⟩ then .qSym else .negOne,
      ⟨fun a _ ha _ ↦ (by dsimp only at ha; split_ifs at ha),
       fun _ b hb _ ↦ (by dsimp only at hb; split_ifs at hb)⟩⟩

private def validWeightingSectorEquiv (ℓ : ℕ) :
    ValidWeighting ℓ ≃ Σ j : Fin (ℓ + 1), Fin j.1 → Bool where
  toFun f :=
    match findOne f.1 with
    | some p =>
      ⟨⟨ℓ - 1 - p.1, by omega⟩, fun t ↦
        f.1 ⟨p.1 + 1 + t.1, by have ht : t.1 < ℓ - 1 - p.1 := t.isLt; omega⟩ == .qSym⟩
    | none =>
      ⟨Fin.last ℓ, fun t ↦ f.1 t == .qSym⟩
  invFun := sectorInvFun ℓ
  left_inv f := by
    apply Subtype.ext
    funext i
    dsimp only
    cases hf : findOne f.1 with
    | some p =>
      have hp : f.1 p = .one := (findOne_eq_some_iff f p).mp hf
      dsimp only [sectorInvFun]
      have hlt : ℓ - 1 - p.1 < ℓ := by omega
      simp only [hlt, ↓reduceDIte]
      by_cases h1 : i.1 < ℓ - 1 - (ℓ - 1 - p.1)
      · simp only [h1, ↓reduceDIte]
        exact (f.2.2 i p hp (Fin.lt_def.mpr (by omega))).symm
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : i.1 = ℓ - 1 - (ℓ - 1 - p.1)
        · simp only [h2, ↓reduceDIte]
          have hi : i = p := Fin.ext (by omega)
          subst hi
          exact hp.symm
        · simp only [h2, ↓reduceDIte]
          have hgt : p < i := Fin.lt_def.mpr (by omega)
          have hidx : (⟨p.1 + 1 + (i.1 - (ℓ - (ℓ - 1 - p.1))), by omega⟩ : Fin ℓ) = i := by
            ext; simp only; omega
          change (if (f.1 ⟨p.1 + 1 + (i.1 - (ℓ - (ℓ - 1 - p.1))), by omega⟩ == .qSym) = true then
            .qSym else .negOne) = f.1 i
          rw [hidx]
          have hne1 : f.1 i ≠ .one := fun h1' ↦ (ne_of_gt hgt) (f.2.1 i p h1' hp)
          cases hfi : f.1 i with
          | one => exact absurd hfi hne1
          | negOne => simp
          | qSym => simp
    | none =>
      have hne1 : f.1 i ≠ .one := (findOne_eq_none_iff f).mp hf i
      dsimp only [sectorInvFun]
      simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
      change (if (f.1 i == .qSym) = true then .qSym else .negOne) = f.1 i
      cases hfi : f.1 i with
      | one => exact absurd hfi hne1
      | negOne => simp
      | qSym => simp
  right_inv s := by
    rcases s with ⟨j, g⟩
    dsimp only
    by_cases hj : j.1 < ℓ
    · have h1 : (sectorInvFun ℓ ⟨j, g⟩).1 ⟨ℓ - 1 - j.1, by omega⟩ = .one := by
        dsimp only [sectorInvFun]
        simp [hj]
      have hfind : findOne (sectorInvFun ℓ ⟨j, g⟩).1 = some ⟨ℓ - 1 - j.1, by omega⟩ :=
        (findOne_eq_some_iff (sectorInvFun ℓ ⟨j, g⟩) ⟨ℓ - 1 - j.1, by omega⟩).mpr h1
      rw [hfind]
      dsimp only
      have hj_eq : (⟨ℓ - 1 - (ℓ - 1 - j.1), by omega⟩ : Fin (ℓ + 1)) = j := by
        ext; simp only; omega
      refine Sigma.ext hj_eq ((Fin.heq_fun_iff (congrArg Fin.val hj_eq)).mpr fun t ↦ ?_)
      dsimp only [sectorInvFun]
      have hnot1 : ¬ (ℓ - 1 - j.1 + 1 + t.1 < ℓ - 1 - j.1) := by omega
      have hnot2 : ¬ (ℓ - 1 - j.1 + 1 + t.1 = ℓ - 1 - j.1) := by omega
      simp only [hj, hnot1, hnot2, ↓reduceDIte]
      have hidx : (⟨ℓ - 1 - j.1 + 1 + t.1 - (ℓ - j.1), by have := t.isLt; omega⟩ : Fin j.1) =
          Fin.cast (congrArg Fin.val hj_eq) t := by
        ext; simp only [Fin.val_cast]; omega
      rw [hidx]
      change ((if g (Fin.cast (congrArg Fin.val hj_eq) t) = true then WeightSym.qSym else .negOne)
        == .qSym) = g (Fin.cast (congrArg Fin.val hj_eq) t)
      cases g (Fin.cast (congrArg Fin.val hj_eq) t) <;> rfl
    · have hj_last : j = Fin.last ℓ := Fin.ext (by simp; omega)
      subst hj_last
      have hfind : findOne (sectorInvFun ℓ ⟨Fin.last ℓ, g⟩).1 = none := by
        rw [findOne_eq_none_iff]
        intro p hp
        dsimp only [sectorInvFun] at hp
        simp only [Fin.val_last, lt_irrefl, ↓reduceDIte] at hp
        split_ifs at hp
      rw [hfind]
      dsimp only
      refine Sigma.ext rfl (heq_of_eq (funext fun t ↦ ?_))
      dsimp only [sectorInvFun]
      simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
      have ht_eq : (⟨t.1, by omega⟩ : Fin (Fin.last ℓ).1) = t := by ext; rfl
      rw [ht_eq]
      change ((if g t = true then WeightSym.qSym else .negOne) == .qSym) = g t
      cases g t <;> rfl

private theorem sum_validWeightingVal_eq_poly {R : Type*} [CommRing R] (ℓ : ℕ) (q : R) :
    (∑ f : ValidWeighting ℓ, validWeightingVal q f) =
      (∑ j ∈ Finset.range ℓ, q ^ (ℓ - 1 - j) * (q - 1) ^ j) + (q - 1) ^ ℓ := by
  have heq : (∑ f : ValidWeighting ℓ, validWeightingVal q f) =
      ∑ j : Fin (ℓ + 1), ∑ g : Fin j.1 → Bool,
        validWeightingVal q ((validWeightingSectorEquiv ℓ).symm ⟨j, g⟩) := by
    calc
      (∑ f : ValidWeighting ℓ, validWeightingVal q f)
          = ∑ s : (j : Fin (ℓ + 1)) × (Fin j.1 → Bool),
              validWeightingVal q ((validWeightingSectorEquiv ℓ).symm s) :=
            Fintype.sum_equiv (validWeightingSectorEquiv ℓ) _ _ fun f ↦ by
              rw [Equiv.symm_apply_apply]
      _ = _ := Fintype.sum_sigma _
  rw [heq, Fin.sum_univ_castSucc]
  have hterm_last :
      (∑ g : Fin (Fin.last ℓ).1 → Bool,
        validWeightingVal q ((validWeightingSectorEquiv ℓ).symm ⟨Fin.last ℓ, g⟩)) =
      (q - 1) ^ ℓ := by
    have hprod :
        (∑ g : Fin ℓ → Bool,
          ∏ i : Fin ℓ, weightSymVal q (if g i then .qSym else .negOne)) =
        ∏ _i : Fin ℓ, (∑ b : Bool, weightSymVal q (if b then .qSym else .negOne)) :=
      (Fintype.prod_sum fun (_ : Fin ℓ) (b : Bool) ↦
        weightSymVal q (if b then .qSym else .negOne)).symm
    have hsum_bool : (∑ b : Bool, weightSymVal q (if b then .qSym else .negOne)) = q - 1 := by
      simp [weightSymVal, sub_eq_add_neg]
    calc
      (∑ g : Fin (Fin.last ℓ).1 → Bool,
          validWeightingVal q ((validWeightingSectorEquiv ℓ).symm ⟨Fin.last ℓ, g⟩))
          = ∑ g : Fin ℓ → Bool,
              ∏ i : Fin ℓ, weightSymVal q (if g i then .qSym else .negOne) := by
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            simp [validWeightingVal, validWeightingSectorEquiv, sectorInvFun]
      _ = ∏ _i : Fin ℓ, (q - 1) := by rw [hprod]; simp only [hsum_bool]
      _ = (q - 1) ^ ℓ := by simp
  have hterm_lt :
      (∑ j : Fin ℓ, ∑ g : Fin j.castSucc.1 → Bool,
        validWeightingVal q ((validWeightingSectorEquiv ℓ).symm ⟨j.castSucc, g⟩)) =
      ∑ j ∈ Finset.range ℓ, q ^ (ℓ - 1 - j) * (q - 1) ^ j := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hval : ∀ g : Fin j.1 → Bool,
        validWeightingVal q ((validWeightingSectorEquiv ℓ).symm ⟨j.castSucc, g⟩) =
          q ^ (ℓ - 1 - j.1) * ∏ t : Fin j.1, weightSymVal q (if g t then .qSym else .negOne) := by
      intro g
      rw [validWeightingVal]
      let p : Finset (Fin ℓ) := Finset.univ.filter fun i : Fin ℓ ↦ i.1 < ℓ - 1 - j.1
      let m : Finset (Fin ℓ) := Finset.univ.filter fun i : Fin ℓ ↦ i.1 = ℓ - 1 - j.1
      let r : Finset (Fin ℓ) := Finset.univ.filter fun i : Fin ℓ ↦ ℓ - 1 - j.1 < i.1
      have hpm : Disjoint p m := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      have hpmr : Disjoint (p ∪ m) r := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [p, m, r, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          at hi1 hi2
        rcases hi1 with ha | hb <;> omega
      have huniv : (Finset.univ : Finset (Fin ℓ)) = (p ∪ m) ∪ r := by
        ext i
        simp only [p, m, r, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          true_iff]
        omega
      conv_lhs => rw [huniv]
      rw [Finset.prod_union hpmr, Finset.prod_union hpm]
      have hp_card : p.card = ℓ - 1 - j.1 := by
        rw [← Finset.card_fin (ℓ - 1 - j.1)]
        refine Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun t _ ↦ ⟨⟨t.1, by omega⟩, by simp [p, t.isLt], rfl⟩)
      have hp_prod : (∏ i ∈ p,
          weightSymVal q (((validWeightingSectorEquiv ℓ).symm ⟨j.castSucc, g⟩).1 i)) =
          q ^ (ℓ - 1 - j.1) := by
        calc
          (∏ i ∈ p, weightSymVal q (((validWeightingSectorEquiv ℓ).symm ⟨j.castSucc, g⟩).1 i))
              = ∏ _i ∈ p, q := by
                refine Finset.prod_congr rfl fun i hi ↦ ?_
                have hlt : i.1 < ℓ - 1 - j.1 := (Finset.mem_filter.mp hi).2
                simp [validWeightingSectorEquiv, sectorInvFun, hlt, weightSymVal]
          _ = q ^ (ℓ - 1 - j.1) := by rw [Finset.prod_const, hp_card]
      have hm_prod : (∏ i ∈ m,
          weightSymVal q (((validWeightingSectorEquiv ℓ).symm ⟨j.castSucc, g⟩).1 i)) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have heq_i : i.1 = ℓ - 1 - j.1 := (Finset.mem_filter.mp hi).2
        simp [validWeightingSectorEquiv, sectorInvFun, heq_i, weightSymVal]
      have hr_prod : (∏ i ∈ r,
          weightSymVal q (((validWeightingSectorEquiv ℓ).symm ⟨j.castSucc, g⟩).1 i)) =
          ∏ t : Fin j.1, weightSymVal q (if g t then .qSym else .negOne) := by
        refine Finset.prod_bij (fun (i : Fin ℓ) hi ↦ (⟨i.1 - (ℓ - j.1), by
            have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin j.1))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a ha b hb heq_t ↦ by
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            have hv : a.1 - (ℓ - j.1) = b.1 - (ℓ - j.1) := congrArg Fin.val heq_t
            ext; omega)
          (fun t _ ↦ ⟨⟨t.1 + (ℓ - j.1), by omega⟩,
            by
              simp only [r, Finset.mem_filter, Finset.mem_univ, true_and]
              omega,
            by ext; simp only; omega⟩)
          (fun i hi ↦ by
            have hgt : ℓ - 1 - j.1 < i.1 := (Finset.mem_filter.mp hi).2
            have hnot1 : ¬ (i.1 < ℓ - 1 - j.1) := by omega
            have hnot2 : ¬ (i.1 = ℓ - 1 - j.1) := by omega
            simp [validWeightingSectorEquiv, sectorInvFun, hnot1, hnot2])
      rw [hp_prod, hm_prod, mul_one, hr_prod]
    calc
      (∑ g : Fin j.castSucc.1 → Bool,
          validWeightingVal q ((validWeightingSectorEquiv ℓ).symm ⟨j.castSucc, g⟩))
          = ∑ g : Fin j.1 → Bool,
              q ^ (ℓ - 1 - j.1) * ∏ t : Fin j.1, weightSymVal q (if g t then .qSym else .negOne) :=
            Finset.sum_congr rfl fun g _ ↦ hval g
      _ = q ^ (ℓ - 1 - j.1) *
            ∑ g : Fin j.1 → Bool,
              ∏ t : Fin j.1, weightSymVal q (if g t then .qSym else .negOne) :=
            (Finset.mul_sum _ _ _).symm
      _ = q ^ (ℓ - 1 - j.1) *
            ∏ _t : Fin j.1, (∑ b : Bool, weightSymVal q (if b then .qSym else .negOne)) := by
            rw [Fintype.prod_sum]
      _ = q ^ (ℓ - 1 - j.1) * (q - 1) ^ j.1 := by
            have hsum_bool : (∑ b : Bool, weightSymVal q (if b then .qSym else .negOne)) =
                q - 1 := by
              simp [weightSymVal, sub_eq_add_neg]
            simp only [hsum_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hterm_last, hterm_lt]

/-- Equation `\eqref{wghtje3}` (Section 6), proved combinatorially via the `{1, -1, q}`
weight-assignment involution `validWeightingInvolution`. -/
theorem sum_pow_sub_one_mul_wordWeightJ {K : Type*} [Field K] {k s n ℓ : ℕ} {w : Word k n}
    (hℓ : EndsWithArithProg s ℓ w) (hℓ1 : ¬ EndsWithArithProg s (ℓ + 1) w)
    {q : K} (hq : q ≠ 0) :
    (∑ j ∈ Finset.range (ℓ + 1), (q - 1) ^ j * wordWeightJ s j q w) = wordWeight s q w := by
  have hle : ℓ ≤ ascDiffCount s w := hℓ.le_ascDiffCount
  have hcomb : (∑ j ∈ Finset.range ℓ, q ^ (ℓ - 1 - j) * (q - 1) ^ j) + (q - 1) ^ ℓ = q ^ ℓ :=
    (sum_validWeightingVal_eq_poly ℓ q).symm.trans (sum_validWeightingVal ℓ q)
  rw [Finset.sum_range_succ]
  have hlast : (q - 1) ^ ℓ * wordWeightJ s ℓ q w =
      q ^ (ascDiffCount s w - ℓ) * (q - 1) ^ ℓ := by
    rw [wordWeightJ_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hℓ1),
      ite_eq_left_iff.mpr (fun h ↦ absurd hℓ h), wordWeight_def]
    have hpow : q ^ ascDiffCount s w = q ^ (ascDiffCount s w - ℓ) * q ^ ℓ := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow, mul_div_cancel_right₀ _ (pow_ne_zero _ hq), mul_comm]
  have hlt :
      (∑ j ∈ Finset.range ℓ, (q - 1) ^ j * wordWeightJ s j q w) =
        q ^ (ascDiffCount s w - ℓ) * ∑ j ∈ Finset.range ℓ, q ^ (ℓ - 1 - j) * (q - 1) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hj1 : EndsWithArithProg s (j + 1) w := hℓ.of_le (by omega)
    rw [wordWeightJ_def, ite_eq_left_iff.mpr (fun h ↦ absurd hj1 h), wordWeight_def]
    have hpow : q ^ ascDiffCount s w =
        q ^ (ascDiffCount s w - ℓ) * q ^ (ℓ - 1 - j) * q ^ (j + 1) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [hpow, mul_div_cancel_right₀ _ (pow_ne_zero _ hq)]
    ring
  rw [hlt, hlast, ← mul_add, hcomb, wordWeight_def, ← pow_add, Nat.sub_add_cancel hle]

/-- Combinatorial proof of the alternative recurrence `\eqref{analtrec}` over any field $K$ for
$q \ne 0$, combining `\eqref{wghtje2}` and `\eqref{wghtje3}`. -/
theorem wordAscPoly_alt_recurrence_comb_field {K : Type*} [Field K] {k s k' k'' n : ℕ}
    (hk'1 : 1 ≤ k') (hk's : k' ≤ s) (hk : k = k' + s * k'')
    (hn : k'' + 1 ≤ n) {q : K} (hq : q ≠ 0) :
    wordAscPoly K k s n q =
      ∑ j ∈ Finset.range (k'' + 1),
        (q - 1) ^ j * ((k : K) - (j : K) * (s : K)) * wordAscPoly K k s (n - j - 1) q := by
  have hnot_top : ∀ w : Word k n, ¬ EndsWithArithProg s (k'' + 1) w := fun w ↦
    not_endsWithArithProg_of_mul_ge (by nlinarith) w
  have hex_max : ∀ w : Word k n,
      ∃ ℓ : ℕ, ℓ ≤ k'' ∧ EndsWithArithProg s ℓ w ∧ ¬ EndsWithArithProg s (ℓ + 1) w := by
    intro w
    set S := (Finset.range (k'' + 1)).filter fun j ↦ EndsWithArithProg s j w
    have h0 : 0 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range, endsWithArithProg_zero_iff]
      exact ⟨Nat.succ_pos _, by omega⟩
    set ℓ := S.max' ⟨0, h0⟩
    have hℓ_mem : ℓ ∈ S := Finset.max'_mem S ⟨0, h0⟩
    have hℓ_props : ℓ < k'' + 1 ∧ EndsWithArithProg s ℓ w := by
      have h1 := Finset.mem_filter.mp hℓ_mem
      exact ⟨Finset.mem_range.mp h1.1, h1.2⟩
    refine ⟨ℓ, by omega, hℓ_props.2, fun hsucc ↦ ?_⟩
    by_cases htop : ℓ = k''
    · rw [htop] at hsucc; exact hnot_top w hsucc
    · have hmem' : ℓ + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsucc⟩
      have hle : ℓ + 1 ≤ ℓ := Finset.le_max' S (ℓ + 1) hmem'
      omega
  have hrhs :
      (∑ j ∈ Finset.range (k'' + 1),
        (q - 1) ^ j * ((k : K) - (j : K) * (s : K)) * wordAscPoly K k s (n - j - 1) q) =
      ∑ j ∈ Finset.range (k'' + 1),
        ∑ w : Word k n,
          if EndsWithArithProg s j w then (q - 1) ^ j * wordWeightJ s j q w else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hle_js : j * s ≤ k := by nlinarith
    have hcast : ((k - j * s : ℕ) : K) = (k : K) - (j : K) * (s : K) := by
      rw [Nat.cast_sub hle_js, Nat.cast_mul]
    rw [mul_assoc, ← hcast, ← sum_wordWeightJ_endsWithArithProg (by omega) hq, Finset.mul_sum,
      Finset.sum_filter]
  rw [hrhs, Finset.sum_comm, wordAscPoly_def]
  refine (Finset.sum_congr rfl fun w _ ↦ ?_).symm
  obtain ⟨ℓ, hℓle, hℓ, hℓ1⟩ := hex_max w
  have hsub : Finset.range (ℓ + 1) ⊆ Finset.range (k'' + 1) := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · calc
      (∑ j ∈ Finset.range (ℓ + 1),
          if EndsWithArithProg s j w then (q - 1) ^ j * wordWeightJ s j q w else 0)
          = ∑ j ∈ Finset.range (ℓ + 1), (q - 1) ^ j * wordWeightJ s j q w := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            exact ite_eq_left_iff.mpr fun h ↦ absurd (hℓ.of_le (by omega)) h
      _ = wordWeight s q w := sum_pow_sub_one_mul_wordWeightJ hℓ hℓ1 hq
      _ = q ^ ascDiffCount s w := rfl
  · intro j hj hnot
    rw [Finset.mem_range] at hj hnot
    exact ite_eq_right_iff.mpr fun h ↦ absurd (h.of_le (by omega)) hℓ1

private theorem eval₂_wordAscPoly {R : Type*} [CommRing R] (k s n : ℕ) (q : R) :
    Polynomial.eval₂RingHom (Int.castRingHom R) q (wordAscPoly ℤ[X] k s n Polynomial.X) =
      wordAscPoly R k s n q := by
  rw [wordAscPoly_def, wordAscPoly_def, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ by simp

private theorem poly_eq_zero_of_eval_nat_succ {P : ℤ[X]}
    (h : ∀ m : ℕ, P.eval ((m : ℤ) + 1) = 0) : P = 0 := by
  by_contra hne
  have hsub : (Finset.range (P.natDegree + 1)).image (fun m : ℕ ↦ (m : ℤ) + 1) ⊆
      P.roots.toFinset := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨m, _, rfl⟩ := hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact h m
  have hinj : Function.Injective (fun m : ℕ ↦ (m : ℤ) + 1) := fun a b hab ↦
    Int.ofNat.inj (add_right_cancel hab)
  have hcard1 : ((Finset.range (P.natDegree + 1)).image (fun m : ℕ ↦ (m : ℤ) + 1)).card =
      P.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hcard2 : P.roots.toFinset.card ≤ P.natDegree :=
    (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
  have hle := Finset.card_le_card hsub
  omega

/-- Combinatorial proof of the alternative recurrence `\eqref{analtrec}` over any commutative ring
`R` and any `q : R`, deduced from `wordAscPoly_alt_recurrence_comb_field` via polynomial
identity in `ℤ[X]`. -/
theorem wordAscPoly_alt_recurrence_comb {R : Type*} [CommRing R] {k s k' k'' n : ℕ}
    (hk'1 : 1 ≤ k') (hk's : k' ≤ s) (hk : k = k' + s * k'')
    (hn : k'' + 1 ≤ n) (q : R) :
    wordAscPoly R k s n q =
      ∑ j ∈ Finset.range (k'' + 1),
        (q - 1) ^ j * ((k : R) - (j : R) * (s : R)) * wordAscPoly R k s (n - j - 1) q := by
  let P : ℤ[X] :=
    wordAscPoly ℤ[X] k s n Polynomial.X -
      ∑ j ∈ Finset.range (k'' + 1),
        (Polynomial.X - 1) ^ j * ((k : ℤ[X]) - (j : ℤ[X]) * (s : ℤ[X])) *
          wordAscPoly ℤ[X] k s (n - j - 1) Polynomial.X
  have hP0 : P = 0 := by
    refine poly_eq_zero_of_eval_nat_succ fun m ↦ ?_
    have hQ := wordAscPoly_alt_recurrence_comb_field (K := ℚ) hk'1 hk's hk hn
      (q := ((m : ℚ) + 1)) (by positivity)
    have hZeval : Polynomial.eval₂RingHom (Int.castRingHom ℚ) ((m : ℚ) + 1) P =
        ((P.eval ((m : ℤ) + 1) : ℤ) : ℚ) := by
      have hhom : Polynomial.eval₂RingHom (Int.castRingHom ℚ) ((m : ℚ) + 1) =
          (Int.castRingHom ℚ).comp (Polynomial.evalRingHom ((m : ℤ) + 1)) := by
        ext <;> simp
      rw [hhom]
      rfl
    have hQ0 : Polynomial.eval₂RingHom (Int.castRingHom ℚ) ((m : ℚ) + 1) P = 0 := by
      simp only [P, map_sub, map_sum, map_mul, map_pow, map_natCast, map_one,
        eval₂_wordAscPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      exact sub_eq_zero.mpr hQ
    rw [hZeval] at hQ0
    exact Int.cast_injective (α := ℚ) (by simpa using hQ0)
  have hev := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) q) hP0
  simp only [P, map_zero, map_sub, map_sum, map_mul, map_pow, map_natCast, map_one,
    eval₂_wordAscPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at hev
  exact sub_eq_zero.mp hev

end Papers.arxiv_2504_03013

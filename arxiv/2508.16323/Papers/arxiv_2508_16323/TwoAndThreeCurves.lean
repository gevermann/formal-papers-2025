module

public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2508_16323.TorusRealization

import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferit Öztürk, "Curves on surfaces with
   prescribed pairwise intersection numbers", arXiv:2508.16323,
   https://arxiv.org/abs/2508.16323v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Genus Bounds, Zero-Entry Reductions, Two Curves, and Three Curves

Formalizes Sections 2.1–2.3 and Theorem 1.3(a) of `arXiv:2508.16323v1` (`kesisen.tex`) under
standard Lean axioms:

## Main declarations
- `realizableOnGenus_of_sub_one_le`, `realizableOnGenus_quad_bound`, `supMinGenus_two`: universal
  genus upper bounds `g(m) ≤ N - 1 ≤ N(N+1)/2 - 2` and `𝔤(2) = 1` (`\ref{section:prel}`).
- `eraseScheme`, `realizableOnTorus_iff_of_entry_zero`, `realizableOnTorus_scheme3_ab0_iff`,
  `minGenus_scheme3_ab0_eq_two`: torus zero-entry reduction and `(a; b, 0)` classification.
- `paramsoln`, `PairSol`, `pairSolQuotientEquiv`, `card_pairSolQuotient`: parametric solution and
  `SL(2, ℤ)` orbit classification (`\ref{paramsoln}`, `\ref{n1cozum}`).
- `hasCircledast_three_iff`, `realizableOnTorus_three_iff`, `threeForbiddenMod`,
  `herdurum_param_iff`: torus realizability and solution space for `3`-schemes (`\ref{herdurum}`,
  `\ref{forbiddenno}`).
- `lemma_coprime_shift`, `realizableOnGenus_two_three`, `supMinGenus_three`,
  `not_isGEndemic_two_three`: coprime shift lemma and `𝔤(3) = 2` with no `2`-endemic `3`-schemes
  (`\ref{triples}`).

## Formalization Notes
- `n1cozum` (`kesisen.tex:408-412`): uses `0 ≤ r < m.natAbs` so `m = ±1` (`r = 0`) and `m < 0`
  are included; orbit count is `φ(m.natAbs)`.
- `(a; b, 0)` (`kesisen.tex:290, 580`): non-torus realizability requires `a ≠ 0`, `b ≠ 0`, and
  `a.natAbs ≠ b.natAbs`.
- `herdurum` (`kesisen.tex:531`): the `2`-adic condition `(⊛₂)` applies only when `2 ∣ g_{123}`,
  matching `HasCircledast` (`\ref{circledast}`).
- `kesisen.tex:603-608`: requires `c ≠ 0` (and `a ≠ b` when asking for `κ < 0`).
-/

public section

open Matrix TauCeti

namespace Papers.arxiv_2508_16323

/-! ### 1. Genus Upper Bounds and Torus Zero-Entry Reductions -/

private lemma sub_one_le_quad_bound {N : ℕ} (hN : 2 ≤ N) :
    N - 1 ≤ N * (N + 1) / 2 - 2 := by
  have hmul : 2 * (N + 1) ≤ N * (N + 1) := Nat.mul_le_mul_right (N + 1) hN
  have hdiv : N + 1 ≤ N * (N + 1) / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith)
  omega

/-- Every `N`-scheme (`2 ≤ N`) is realizable on any closed oriented surface of genus
`g ≥ N - 1`. -/
theorem realizableOnGenus_of_sub_one_le {N g : ℕ} (hN : 2 ≤ N) (hg : N - 1 ≤ g)
    (m : NScheme N) : RealizableOnGenus g m := by
  have hg1 : 1 ≤ g := by omega
  let h := N - 1
  have hh : 0 < h := by omega
  let vL : Fin N → Fin g → ℤ := fun i k ↦
    if _ : k.val < h then
      if _ : i.val < h then
        if _ : k.val < i.val then m ⟨k.val, by omega⟩ i else 0
      else if k.val = 0 then m ⟨0, by omega⟩ i
      else m ⟨0, by omega⟩ ⟨k.val, by omega⟩ + m ⟨k.val, by omega⟩ i
    else 0
  let vR : Fin N → Fin g → ℤ := fun i k ↦
    if _ : i.val < h then (if (⟨i.val, by omega⟩ : Fin g) = k then 1 else 0)
    else if (⟨0, hg1⟩ : Fin g) = k then 1 else 0
  let v : Fin N → Fin (g + g) → ℤ := fun i ↦ Fin.addCases (vL i) (vR i)
  have hvL : ∀ i k, v i (Fin.castAdd g k) = vL i k := fun i k ↦ Fin.addCases_left k
  have hvR : ∀ i k, v i (Fin.natAdd g k) = vR i k := fun i k ↦ Fin.addCases_right k
  refine realizableOnGenus_of_primitive_vectors hg1 m v (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · by_cases hi : i.val < h
    · refine isPrimitiveVec_of_eq_one (Fin.natAdd g ⟨i.val, by omega⟩) ?_
      rw [hvR]; dsimp only [vR]; rw [dite_eq_left hi, ite_eq_left rfl]
    · refine isPrimitiveVec_of_eq_one (Fin.natAdd g ⟨0, hg1⟩) ?_
      rw [hvR]; dsimp only [vR]; rw [dite_eq_right hi, ite_eq_left rfl]
  · rw [dotProduct_jFin_mulVec, Finset.sum_sub_distrib]
    have hih : i.val < h := by omega
    have h1 : ∑ k : Fin g, v i (Fin.natAdd g k) * v j (Fin.castAdd g k) =
        vL j ⟨i.val, by omega⟩ := by
      simp only [hvR, hvL, vR, dite_eq_left hih, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases hj : j.val < h
    · have h2 : ∑ k : Fin g, v i (Fin.castAdd g k) * v j (Fin.natAdd g k) =
          vL i ⟨j.val, by omega⟩ := by
        simp only [hvL, hvR, vR, dite_eq_left hj, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hL1 : vL j ⟨i.val, by omega⟩ = m i j := by
        dsimp only [vL]; rw [dite_eq_left hih, dite_eq_left hj, dite_eq_left (Fin.lt_def.mp hij)]
      have hL2 : vL i ⟨j.val, by omega⟩ = 0 := by
        dsimp only [vL]; rw [dite_eq_left hj, dite_eq_left hih,
          dite_eq_right (by show ¬ j.val < i.val; omega)]
      rw [h1, h2, hL1, hL2, sub_zero]
    · have h2 : ∑ k : Fin g, v i (Fin.castAdd g k) * v j (Fin.natAdd g k) =
          vL i ⟨0, hg1⟩ := by
        simp only [hvL, hvR, vR, dite_eq_right hj, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [h1, h2]
      by_cases hi0 : i.val = 0
      · have hL1 : vL j ⟨i.val, by omega⟩ = m i j := by
          dsimp only [vL]; rw [dite_eq_left hih, dite_eq_right hj, ite_eq_left hi0]
          exact congrArg (fun x ↦ m x j) (Fin.ext hi0.symm)
        have hL2 : vL i ⟨0, hg1⟩ = 0 := by
          dsimp only [vL]; rw [dite_eq_left hh, dite_eq_left hih,
            dite_eq_right (by show ¬ (0 : ℕ) < i.val; omega)]
        rw [hL1, hL2, sub_zero]
      · have hL1 : vL j ⟨i.val, by omega⟩ = m ⟨0, by omega⟩ ⟨i.val, by omega⟩ + m i j := by
          dsimp only [vL]; rw [dite_eq_left hih, dite_eq_right hj, ite_eq_right hi0]
        have hL2 : vL i ⟨0, hg1⟩ = m ⟨0, by omega⟩ i := by
          dsimp only [vL]; rw [dite_eq_left hh, dite_eq_left hih,
            dite_eq_left (by show 0 < i.val; omega)]
        rw [hL1, hL2, show (⟨i.val, by omega⟩ : Fin N) = i from Fin.ext rfl]; ring

/-- Every `N`-scheme (`2 ≤ N`) has `minGenus m ≤ N - 1`. -/
theorem minGenus_le_sub_one {N : ℕ} (hN : 2 ≤ N) (m : NScheme N) : minGenus m ≤ N - 1 :=
  minGenus_le_of_realizableOnGenus (realizableOnGenus_sub_one hN m)

/-- Every `N`-scheme (`2 ≤ N`) is realizable on genus `N * (N + 1) / 2 - 2`. -/
theorem realizableOnGenus_quad_bound {N : ℕ} (hN : 2 ≤ N) (m : NScheme N) :
    RealizableOnGenus (N * (N + 1) / 2 - 2) m :=
  realizableOnGenus_of_sub_one_le hN (sub_one_le_quad_bound hN) m

/-- Every `N`-scheme (`2 ≤ N`) has `minGenus m ≤ N * (N + 1) / 2 - 2`. -/
theorem minGenus_le_quad_bound {N : ℕ} (hN : 2 ≤ N) (m : NScheme N) :
    minGenus m ≤ N * (N + 1) / 2 - 2 :=
  minGenus_le_of_realizableOnGenus (realizableOnGenus_quad_bound hN m)

/-- Universal upper bound `supMinGenus N ≤ N - 1` for all `N ≥ 2`. -/
theorem supMinGenus_le_sub_one {N : ℕ} (hN : 2 ≤ N) : supMinGenus N ≤ N - 1 := by
  rw [supMinGenus_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨m, rfl⟩
  exact minGenus_le_sub_one hN m

/-- Loose upper bound `supMinGenus N ≤ N * (N + 1) / 2 - 2` from Section 2.1. -/
theorem supMinGenus_le_quad_bound {N : ℕ} (hN : 2 ≤ N) :
    supMinGenus N ≤ N * (N + 1) / 2 - 2 :=
  (supMinGenus_le_sub_one hN).trans (sub_one_le_quad_bound hN)

/-- `supMinGenus 2 = 1`: every `2`-scheme is torus-realizable, and nonzero `2`-schemes are not
realizable on the `2`-sphere. -/
theorem supMinGenus_two : supMinGenus 2 = 1 := by
  refine le_antisymm (supMinGenus_le_sub_one (by decide)) ?_
  have h1 : 1 ≤ minGenus (NScheme.scheme2 1) := by
    by_contra hlt
    have h0 : minGenus (NScheme.scheme2 1) = 0 := by omega
    rw [minGenus_eq_zero_iff] at h0
    have heq := congrFun (congrFun (congrArg DFunLike.coe h0) 0) 1
    simp at heq
  have hbdd : BddAbove (Set.range (fun m : NScheme 2 ↦ minGenus m)) :=
    ⟨1, by rintro _ ⟨m, rfl⟩; exact minGenus_le_sub_one (by decide) m⟩
  rw [supMinGenus_def]
  exact h1.trans (le_csSup hbdd ⟨NScheme.scheme2 1, rfl⟩)

/-- Order embedding `Fin (N - 1) ↪o Fin N` omitting `i : Fin N`. -/
def eraseIdx {N : ℕ} (i : Fin N) : Fin (N - 1) ↪o Fin N where
  toFun a := ((i.cast (Nat.succ_pred_eq_of_pos i.pos).symm).succAbove a).cast
    (Nat.succ_pred_eq_of_pos i.pos)
  inj' a b h := by
    apply Fin.succAbove_right_injective (p := i.cast (Nat.succ_pred_eq_of_pos i.pos).symm)
    ext; simpa using congrArg Fin.val h
  map_rel_iff' {a b} := by
    change (((i.cast (Nat.succ_pred_eq_of_pos i.pos).symm).succAbove a).val ≤
      ((i.cast (Nat.succ_pred_eq_of_pos i.pos).symm).succAbove b).val) ↔ a ≤ b
    exact Fin.succAbove_le_succAbove_iff

private lemma eraseIdx_val {N : ℕ} (i : Fin N) (a : Fin (N - 1)) :
    (eraseIdx i a).val = ((i.cast (Nat.succ_pred_eq_of_pos i.pos).symm).succAbove a).val := rfl

theorem eraseIdx_ne {N : ℕ} (i : Fin N) (a : Fin (N - 1)) : eraseIdx i a ≠ i := fun h ↦
  Fin.succAbove_ne (i.cast (Nat.succ_pred_eq_of_pos i.pos).symm) a
    (Fin.ext (by rw [← eraseIdx_val]; exact congrArg Fin.val h))

theorem eraseIdx_succ_apply {n : ℕ} (i : Fin (n + 1)) (a : Fin n) :
    eraseIdx i a = i.succAbove a := by ext; rw [eraseIdx_val]; rfl

theorem exists_eraseIdx_eq {N : ℕ} {i k : Fin N} (hik : k ≠ i) :
    ∃ a : Fin (N - 1), eraseIdx i a = k := by
  have hk' : k.cast (Nat.succ_pred_eq_of_pos i.pos).symm ≠
      i.cast (Nat.succ_pred_eq_of_pos i.pos).symm :=
    fun h ↦ hik (Fin.ext (by simpa using congrArg Fin.val h))
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hk'
  exact ⟨a, Fin.ext (by rw [eraseIdx_val]; exact congrArg Fin.val ha)⟩

/-- The `(N - 1)`-scheme obtained by deleting index `i : Fin N`. -/
def eraseScheme {N : ℕ} (m : NScheme N) (i : Fin N) : NScheme (N - 1) where
  toFun a b := m (eraseIdx i a) (eraseIdx i b)
  skew' _ _ := m.skew _ _

theorem eraseScheme_def {N : ℕ} (m : NScheme N) (i : Fin N) :
    eraseScheme m i = ⟨fun a b ↦ m (eraseIdx i a) (eraseIdx i b), fun _ _ ↦ m.skew _ _⟩ := by
  rfl

@[simp]
theorem eraseScheme_apply {N : ℕ} (m : NScheme N) (i : Fin N) (a b : Fin (N - 1)) :
    eraseScheme m i a b = m (eraseIdx i a) (eraseIdx i b) := by rfl

private lemma realizableOnTorus_of_erase_mul {N : ℕ} (m : NScheme N) (i j : Fin N) (hij : i ≠ j)
    (ε : ℤ) (hε : ε = 0 ∨ ε = 1 ∨ ε = -1) (hrow : ∀ k, m i k = ε * m j k)
    (her : RealizableOnTorus (eraseScheme m i)) : RealizableOnTorus m := by
  obtain ⟨v', hv', hdet'⟩ := exists_vectors_of_realizableOnTorus her
  obtain ⟨j', hj'⟩ := exists_eraseIdx_eq hij.symm
  classical
  let v : Fin N → Fin 2 → ℤ := fun k ↦
    if hk : k = i then ε • v' j' else v' (exists_eraseIdx_eq hk).choose
  have hv_ne : ∀ {k : Fin N} (hk : k ≠ i) (k' : Fin (N - 1)), eraseIdx i k' = k → v k = v' k' :=
    fun hk k' hk' ↦ by
      dsimp only [v]; rw [dite_eq_right hk]
      congr 1; exact (eraseIdx i).injective ((exists_eraseIdx_eq hk).choose_spec.trans hk'.symm)
  have hdet'_all : ∀ a' b', v' a' 0 * v' b' 1 - v' a' 1 * v' b' 0 = eraseScheme m i a' b' :=
    fun a' b' ↦ by
      rcases lt_trichotomy a' b' with hab | rfl | hba
      · exact hdet' a' b' hab
      · simp; ring
      · rw [(eraseScheme m i).skew b' a', ← hdet' b' a' hba]; ring
  refine realizableOnTorus_of_vectors m v (fun k ↦ ?_) (fun a b hab ↦ ?_)
  · dsimp only [v]; split_ifs
    · rcases hε with rfl | rfl | rfl
      · left; simp
      · simpa using hv' j'
      · rcases hv' j' with h0 | hprim
        · left; simp [h0]
        · right; simpa using hprim.neg
    · exact hv' _
  · by_cases ha : a = i
    · subst ha
      obtain ⟨b', hb'⟩ := exists_eraseIdx_eq hab.ne'
      rw [hv_ne hab.ne' b' hb', show v a = ε • v' j' from dite_eq_left rfl]
      simp only [Pi.smul_apply, smul_eq_mul]
      calc (ε * v' j' 0) * v' b' 1 - (ε * v' j' 1) * v' b' 0
          = ε * (v' j' 0 * v' b' 1 - v' j' 1 * v' b' 0) := by ring
        _ = ε * m j b := by rw [hdet'_all j' b', eraseScheme_apply, hj', hb']
        _ = m a b := (hrow b).symm
    · by_cases hb : b = i
      · subst hb
        obtain ⟨a', ha'⟩ := exists_eraseIdx_eq hab.ne
        rw [hv_ne hab.ne a' ha', show v b = ε • v' j' from dite_eq_left rfl]
        simp only [Pi.smul_apply, smul_eq_mul]
        calc v' a' 0 * (ε * v' j' 1) - v' a' 1 * (ε * v' j' 0)
            = -(ε * (v' j' 0 * v' a' 1 - v' j' 1 * v' a' 0)) := by ring
          _ = -(ε * m j a) := by rw [hdet'_all j' a', eraseScheme_apply, hj', ha']
          _ = m a b := by rw [← hrow a, m.skew b a]
      · obtain ⟨a', ha'⟩ := exists_eraseIdx_eq ha
        obtain ⟨b', hb'⟩ := exists_eraseIdx_eq hb
        rw [hv_ne ha a' ha', hv_ne hb b' hb',
          hdet' a' b' ((eraseIdx i).lt_iff_lt.mp (by rw [ha', hb']; exact hab)),
          eraseScheme_apply, ha', hb']

/-- Zero-entry torus reduction (`kesisen.tex:278-284`): if `m i j = 0` (`i < j`), then `m` is
torus-realizable if and only if either `i` or `j` has all zero entries and its erased
`(N - 1)`-scheme is torus-realizable, or row `i` is `±1` times row `j` and `eraseScheme m i` is
torus-realizable. -/
theorem realizableOnTorus_iff_of_entry_zero {N : ℕ} {m : NScheme N} {i j : Fin N}
    (hij : i < j) (hm0 : m i j = 0) :
    RealizableOnTorus m ↔
      (∀ k, m i k = 0) ∧ RealizableOnTorus (eraseScheme m i) ∨
      (∀ k, m j k = 0) ∧ RealizableOnTorus (eraseScheme m j) ∨
      (∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ k, m i k = ε * m j k) ∧
        RealizableOnTorus (eraseScheme m i) := by
  constructor
  · intro hm
    obtain ⟨v, hv, hdet⟩ := exists_vectors_of_realizableOnTorus hm
    have hdet_all : ∀ a b : Fin N, v a 0 * v b 1 - v a 1 * v b 0 = m a b := fun a b ↦ by
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact hdet a b hab
      · simp; ring
      · rw [m.skew b a, ← hdet b a hba]; ring
    have her_of : ∀ idx : Fin N, RealizableOnTorus (eraseScheme m idx) := fun idx ↦
      realizableOnTorus_of_vectors (eraseScheme m idx) (fun a ↦ v (eraseIdx idx a))
        (fun a ↦ hv _) fun a b hab ↦
          hdet (eraseIdx idx a) (eraseIdx idx b) ((eraseIdx idx).lt_iff_lt.mpr hab)
    rcases hv i with hi0 | hiprim
    · exact Or.inl ⟨fun k ↦ by rw [← hdet_all i k, hi0]; simp, her_of i⟩
    · rcases hv j with hj0 | hjprim
      · exact Or.inr (Or.inl ⟨fun k ↦ by rw [← hdet_all j k, hj0]; simp, her_of j⟩)
      · right; right
        refine ⟨?_, her_of i⟩
        rcases hiprim.collinear_fin2 hjprim ((hdet i j hij).trans hm0) with heq | heq
        · exact ⟨1, Or.inl rfl, fun k ↦ by rw [one_mul, ← hdet_all i k, ← hdet_all j k, heq]⟩
        · exact ⟨-1, Or.inr rfl, fun k ↦ by rw [← hdet_all i k, ← hdet_all j k, heq]; simp; ring⟩
  · rintro (⟨h0, her⟩ | ⟨h0, her⟩ | ⟨⟨ε, hε, hrow⟩, her⟩)
    · exact realizableOnTorus_of_erase_mul m i j hij.ne 0 (Or.inl rfl) (fun k ↦ by simp [h0 k]) her
    · exact realizableOnTorus_of_erase_mul m j i hij.ne' 0 (Or.inl rfl)
        (fun k ↦ by simp [h0 k]) her
    · exact realizableOnTorus_of_erase_mul m i j hij.ne ε (Or.inr hε) hrow her

private lemma realizableOnTorus_scheme3_of_vecs (a b c : ℤ) (v0 v1 v2 : Fin 2 → ℤ)
    (h0 : v0 = 0 ∨ IsPrimitiveVec v0) (h1 : v1 = 0 ∨ IsPrimitiveVec v1)
    (h2 : v2 = 0 ∨ IsPrimitiveVec v2)
    (d01 : v0 0 * v1 1 - v0 1 * v1 0 = a) (d02 : v0 0 * v2 1 - v0 1 * v2 0 = b)
    (d12 : v1 0 * v2 1 - v1 1 * v2 0 = c) :
    RealizableOnTorus (NScheme.scheme3 a b c) := by
  refine realizableOnTorus_of_vectors (NScheme.scheme3 a b c) ![v0, v1, v2] ?_ ?_
  · intro i; fin_cases i <;> assumption
  · intro i j hij; fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    · simpa using d01
    · simpa using d02
    · simpa using d12

/-- The `4`-scheme `(a; 0, 0; 0, 0, 0)` is torus-realizable (`kesisen.tex:288`). -/
theorem realizableOnTorus_scheme4_a_zeros (a : ℤ) :
    RealizableOnTorus (NScheme.scheme4 a 0 0 0 0 0) := by
  refine realizableOnTorus_of_vectors (NScheme.scheme4 a 0 0 0 0 0)
    ![![1, 0], ![1, a], 0, 0] (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · fin_cases i <;> first | exact Or.inl rfl | exact Or.inr (isPrimitiveVec_of_eq_one 0 rfl)
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- The `3`-scheme `(a; a, 0)` is torus-realizable (`kesisen.tex:289`). -/
theorem realizableOnTorus_scheme3_a_a_zero (a : ℤ) :
    RealizableOnTorus (NScheme.scheme3 a a 0) :=
  realizableOnTorus_scheme3_of_vecs a a 0 ![1, 0] ![1, a] ![1, a]
    (Or.inr (isPrimitiveVec_of_eq_one 0 rfl)) (Or.inr (isPrimitiveVec_of_eq_one 0 rfl))
    (Or.inr (isPrimitiveVec_of_eq_one 0 rfl)) (by simp) (by simp) (by simp)

/-- The `3`-scheme `(a; -a, 0)` is torus-realizable. -/
theorem realizableOnTorus_scheme3_a_neg_a_zero (a : ℤ) :
    RealizableOnTorus (NScheme.scheme3 a (-a) 0) :=
  realizableOnTorus_scheme3_of_vecs a (-a) 0 ![1, 0] ![1, a] ![-1, -a]
    (Or.inr (isPrimitiveVec_of_eq_one 0 rfl)) (Or.inr (isPrimitiveVec_of_eq_one 0 rfl))
    (Or.inr (isPrimitiveVec_of_eq_neg_one 0 rfl)) (by simp) (by simp) (by simp)

/-- Exact torus realizability characterization for `(a; b, 0)`. -/
theorem realizableOnTorus_scheme3_ab0_iff (a b : ℤ) :
    RealizableOnTorus (NScheme.scheme3 a b 0) ↔ a = 0 ∨ b = 0 ∨ a.natAbs = b.natAbs := by
  constructor
  · intro hm
    rw [realizableOnTorus_iff_of_entry_zero (by decide : (1 : Fin 3) < 2)
      (NScheme.scheme3_12 a b 0)] at hm
    rcases hm with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨⟨ε, hε, hrow⟩, _⟩
    · left; have h := h1 0; rw [NScheme.skew, NScheme.scheme3_01] at h; omega
    · right; left; have h := h2 0; rw [NScheme.skew, NScheme.scheme3_02] at h; omega
    · right; right
      have h := hrow 0
      rw [NScheme.skew, NScheme.scheme3_01, NScheme.skew, NScheme.scheme3_02] at h
      rcases hε with rfl | rfl <;> [ (have : a = b := by omega); (have : a = -b := by omega) ]
      · rw [this]
      · rw [this, Int.natAbs_neg]
  · rintro (rfl | rfl | hab)
    · exact realizableOnTorus_scheme3_of_vecs 0 b 0 ![1, 0] 0 ![1, b]
        (Or.inr (isPrimitiveVec_of_eq_one 0 rfl)) (Or.inl rfl)
        (Or.inr (isPrimitiveVec_of_eq_one 0 rfl)) (by simp) (by simp) (by simp)
    · exact realizableOnTorus_scheme3_of_vecs a 0 0 ![1, 0] ![1, a] 0
        (Or.inr (isPrimitiveVec_of_eq_one 0 rfl)) (Or.inr (isPrimitiveVec_of_eq_one 0 rfl))
        (Or.inl rfl) (by simp) (by simp) (by simp)
    · rcases Int.natAbs_eq_natAbs_iff.mp hab with rfl | rfl
      · exact realizableOnTorus_scheme3_a_a_zero a
      · simpa only [neg_neg] using realizableOnTorus_scheme3_a_neg_a_zero (-b)

/-- Sharp nonzero torus realizability criterion for `(a; b, 0)`. -/
theorem realizableOnTorus_scheme3_ab0_nonzero_iff {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    RealizableOnTorus (NScheme.scheme3 a b 0) ↔ a.natAbs = b.natAbs := by
  rw [realizableOnTorus_scheme3_ab0_iff]; simp [ha, hb]

/-- For nonzero `a, b` with `|a| ≠ |b|`, `(a; b, 0) = (b; b, 0) + (a - b; 0, 0)` has minimal
genus `2` (`kesisen.tex:290, 309-312`). -/
theorem minGenus_scheme3_ab0_eq_two {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hne : a.natAbs ≠ b.natAbs) : minGenus (NScheme.scheme3 a b 0) = 2 := by
  have hsum : NScheme.scheme3 a b 0 = NScheme.scheme3 b b 0 + NScheme.scheme3 (a - b) 0 0 := by
    ext i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hg2 : RealizableOnGenus 2 (NScheme.scheme3 a b 0) := by
    rw [hsum]
    exact realizableOnTorus_add (realizableOnTorus_scheme3_a_a_zero b)
      ((realizableOnTorus_scheme3_ab0_iff (a - b) 0).mpr (Or.inr (Or.inl rfl)))
  have hle : minGenus (NScheme.scheme3 a b 0) ≤ 2 := minGenus_le_of_realizableOnGenus hg2
  have hnot0 : minGenus (NScheme.scheme3 a b 0) ≠ 0 := fun h0 ↦ by
    rw [minGenus_eq_zero_iff] at h0
    have heq := congrFun (congrFun (congrArg DFunLike.coe h0) 0) 1
    rw [NScheme.scheme3_01, NScheme.zero_apply] at heq; exact ha heq
  have hnot1 : minGenus (NScheme.scheme3 a b 0) ≠ 1 := fun h1' ↦ by
    have hmem : RealizableOnGenus (minGenus (NScheme.scheme3 a b 0)) (NScheme.scheme3 a b 0) := by
      rw [minGenus_def]; exact Nat.sInf_mem (realizableOnGenus_nonempty _)
    rw [h1', ← realizableOnTorus_def, realizableOnTorus_scheme3_ab0_nonzero_iff ha hb] at hmem
    exact hne hmem
  omega

/-! ### 2. Two Curves: Parametrization and `SL(2, ℤ)` Orbits -/

/-- Parametric description of all integer solutions `(p, r)` to `p * s - r * q = m` under
`(s, q) = (q, m) = (s, m)` (`\ref{paramsoln}`). -/
theorem paramsoln {m s q x y : ℤ}
    (htri : Int.gcd s q = Int.gcd q m ∧ Int.gcd q m = Int.gcd s m)
    (hxy : x * (s / (Int.gcd s q : ℤ)) - y * (q / (Int.gcd s q : ℤ)) = 1) (p r : ℤ) :
    p * s - r * q = m ↔
      ∃ κ : ℤ, p = x * (m / (Int.gcd s q : ℤ)) + κ * (q / (Int.gcd s q : ℤ)) ∧
        r = y * (m / (Int.gcd s q : ℤ)) + κ * (s / (Int.gcd s q : ℤ)) := by
  let g : ℕ := Int.gcd s q
  have hg_ne : (g : ℤ) ≠ 0 := fun hg0 ↦ by
    simp only [g, hg0, Int.ediv_zero, mul_zero, sub_zero] at hxy; omega
  have hgs : (g : ℤ) ∣ s := Int.gcd_dvd_left s q
  have hgq : (g : ℤ) ∣ q := Int.gcd_dvd_right s q
  have hgm : (g : ℤ) ∣ m := by
    have : g = Int.gcd q m := htri.1; rw [this]; exact Int.gcd_dvd_right q m
  let s' := s / (g : ℤ); let q' := q / (g : ℤ); let m' := m / (g : ℤ)
  have hs : s = (g : ℤ) * s' := (Int.mul_ediv_cancel' hgs).symm
  have hq : q = (g : ℤ) * q' := (Int.mul_ediv_cancel' hgq).symm
  have hm : m = (g : ℤ) * m' := (Int.mul_ediv_cancel' hgm).symm
  constructor
  · intro heq
    have heq' : p * s' - r * q' = m' := mul_left_cancel₀ hg_ne <| by
      calc (g : ℤ) * (p * s' - r * q') = p * ((g : ℤ) * s') - r * ((g : ℤ) * q') := by ring
        _ = m := by rw [← hs, ← hq, heq]
        _ = (g : ℤ) * m' := hm
    refine ⟨r * x - p * y, ?_, ?_⟩
    · linear_combination -p * hxy + x * heq'
    · linear_combination -r * hxy + y * heq'
  · rintro ⟨κ, rfl, rfl⟩
    calc (x * m' + κ * q') * s - (y * m' + κ * s') * q
        = (g : ℤ) * (m' * (x * s' - y * q')) := by rw [hs, hq]; ring
      _ = m := by rw [hxy, mul_one, ← hm]

/-- The set of `2 × 2` integer matrices of determinant `m` whose two columns are primitive
integer vectors (`\ref{n1cozum}`). -/
@[ext]
structure PairSol (m : ℤ) where
  /-- Underlying `2 × 2` integer matrix. -/
  mat : Matrix (Fin 2) (Fin 2) ℤ
  /-- Determinant equals `m`. -/
  det_eq : mat.det = m
  /-- First column is a primitive integer vector. -/
  col0_prim : IsPrimitiveVec (fun i ↦ mat i 0)
  /-- Second column is a primitive integer vector. -/
  col1_prim : IsPrimitiveVec (fun i ↦ mat i 1)

private def slToGL (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : GL (Fin 2) ℤ where
  val := A.1
  inv := (A⁻¹).1
  val_inv := by rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
  inv_val := by rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl

instance (m : ℤ) : SMul (Matrix.SpecialLinearGroup (Fin 2) ℤ) (PairSol m) where
  smul A S :=
    { mat := A.1 * S.mat
      det_eq := by rw [Matrix.det_mul, A.prop, one_mul, S.det_eq]
      col0_prim := by
        have hcol : (fun i ↦ (A.1 * S.mat) i 0) = (slToGL A).val *ᵥ (fun i ↦ S.mat i 0) := by
          ext i; simp [slToGL, Matrix.mulVec, dotProduct, Matrix.mul_apply]
        rw [hcol]; exact S.col0_prim.map_gl (slToGL A)
      col1_prim := by
        have hcol : (fun i ↦ (A.1 * S.mat) i 1) = (slToGL A).val *ᵥ (fun i ↦ S.mat i 1) := by
          ext i; simp [slToGL, Matrix.mulVec, dotProduct, Matrix.mul_apply]
        rw [hcol]; exact S.col1_prim.map_gl (slToGL A) }

@[simp]
theorem pairSol_smul_mat {m : ℤ} (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (S : PairSol m) :
    (A • S).mat = A.1 * S.mat := by rfl

instance (m : ℤ) : MulAction (Matrix.SpecialLinearGroup (Fin 2) ℤ) (PairSol m) where
  one_smul S := PairSol.ext (by simp)
  mul_smul A B S := PairSol.ext (by simp [Matrix.mul_assoc])

/-- Upper-triangular orbit representative matrix `[[1, r], [0, m]]`. -/
def solMatrix (m r : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else r) else (if j = 0 then 0 else m)

@[simp] theorem solMatrix_00 (m r : ℤ) : solMatrix m r 0 0 = 1 := by simp [solMatrix]
@[simp] theorem solMatrix_01 (m r : ℤ) : solMatrix m r 0 1 = r := by simp [solMatrix]
@[simp] theorem solMatrix_10 (m r : ℤ) : solMatrix m r 1 0 = 0 := by simp [solMatrix]
@[simp] theorem solMatrix_11 (m r : ℤ) : solMatrix m r 1 1 = m := by simp [solMatrix]

/-- Canonical `PairSol m` representative `[[1, r], [0, m]]` with `Nat.Coprime r m.natAbs`. -/
def solRep (m : ℤ) (r : ℕ) (hr : Nat.Coprime r m.natAbs) : PairSol m where
  mat := solMatrix m r
  det_eq := by rw [Matrix.det_fin_two]; simp
  col0_prim := isPrimitiveVec_of_eq_one 0 (by simp)
  col1_prim := by rw [isPrimitiveVec_fin2_iff_gcd]; simpa [Int.gcd] using hr

@[simp]
theorem solRep_mat (m : ℤ) (r : ℕ) (hr : Nat.Coprime r m.natAbs) :
    (solRep m r hr).mat = solMatrix m r := by rfl

/-- `SL(2, ℤ)` acts freely on `PairSol m` whenever `m ≠ 0` (`\ref{n1cozum}`). -/
theorem sl2_action_free_pairSol {m : ℤ} (hm : m ≠ 0)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (S : PairSol m) (h : A • S = S) : A = 1 := by
  have h1 : A.1 * S.mat = S.mat := congrArg PairSol.mat h
  have h2 := congrArg (· * S.mat.adjugate) h1
  rw [Matrix.mul_assoc, Matrix.mul_adjugate, S.det_eq, Matrix.mul_smul, Matrix.mul_one] at h2
  ext i j
  have hij := congrFun (congrFun h2 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact mul_left_cancel₀ hm hij

/-- Each `SL(2, ℤ)` orbit in `PairSol m` (`m ≠ 0`) is equivalent to `SL(2, ℤ)`. -/
noncomputable def pairSolOrbitEquivSL2 {m : ℤ} (hm : m ≠ 0) (S : PairSol m) :
    MulAction.orbit (Matrix.SpecialLinearGroup (Fin 2) ℤ) S ≃
      Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  Equiv.symm <| Equiv.ofBijective
    (fun A ↦ ⟨A • S, A, rfl⟩)
    ⟨fun A₁ A₂ h ↦ by
      have h' : (A₂⁻¹ * A₁) • S = S := by
        rw [mul_smul, show A₁ • S = A₂ • S from congrArg Subtype.val h, inv_smul_smul]
      exact (eq_of_inv_mul_eq_one (sl2_action_free_pairSol hm (A₂⁻¹ * A₁) S h')).symm,
     fun ⟨_, A, hA⟩ ↦ ⟨A, Subtype.ext hA⟩⟩

private def mkSL2 (a b c d : ℤ) (hdet : a * d - b * c = 1) :
    Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d),
    by rw [Matrix.det_fin_two]; exact hdet⟩

/-- Every `S ∈ PairSol m` (`m ≠ 0`) is `SL(2, ℤ)`-equivalent to a unique canonical representative
`solRep m r hr` with `r < m.natAbs` (`\ref{n1cozum}`). -/
theorem exists_solRep_of_pairSol {m : ℤ} (hm : m ≠ 0) (S : PairSol m) :
    ∃ (r : ℕ) (hr : Nat.Coprime r m.natAbs),
      r < m.natAbs ∧ ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℤ, A • S = solRep m r hr := by
  have hcol0 := (isPrimitiveVec_fin2_iff_gcd _).mp S.col0_prim
  let p := S.mat 0 0; let q := S.mat 1 0
  let u := Int.gcdA p q; let v := Int.gcdB p q
  have hbez : u * p + v * q = 1 := by
    have h := Int.gcd_eq_gcd_ab p q
    rw [show Int.gcd p q = 1 from hcol0, Nat.cast_one] at h; linarith
  let A₀ := mkSL2 u v (-q) p (by linarith)
  let S₁ := A₀ • S
  have h100 : S₁.mat 0 0 = 1 := by
    change (A₀.1 * S.mat) 0 0 = 1; rw [Matrix.mul_apply, Fin.sum_univ_two]; exact hbez
  have h110 : S₁.mat 1 0 = 0 := by
    change (A₀.1 * S.mat) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]; change (-q) * p + p * q = 0; ring
  have h111 : S₁.mat 1 1 = m := by
    have hd := S₁.det_eq
    rw [Matrix.det_fin_two, h100, h110, one_mul, mul_zero, sub_zero] at hd; exact hd
  let x := S₁.mat 0 1; let rInt : ℤ := x % m; let t : ℤ := -(x / m)
  have hr0 : 0 ≤ rInt := Int.emod_nonneg x hm
  have hrlt : rInt < (m.natAbs : ℤ) := Int.emod_lt x hm
  have hxtm : x + t * m = rInt := by linarith [Int.mul_ediv_add_emod x m]
  let A₁ := mkSL2 1 t 0 1 (by ring)
  let S₂ := (A₁ * A₀) • S
  have h2_eq : S₂.mat = solMatrix m rInt := by
    have hs2 : S₂.mat = A₁.1 * S₁.mat := by simp [S₂, S₁, mul_smul]
    rw [hs2]; ext i j; fin_cases i <;> fin_cases j
    · simp [A₁, mkSL2, Matrix.mul_apply, Fin.sum_univ_two, h100, h110]
    · simpa [A₁, mkSL2, Matrix.mul_apply, Fin.sum_univ_two, h111] using hxtm
    · simp [A₁, mkSL2, Matrix.mul_apply, Fin.sum_univ_two, h110]
    · simp [A₁, mkSL2, Matrix.mul_apply, Fin.sum_univ_two, h111]
  let r : ℕ := rInt.toNat
  have hr_coe : (r : ℤ) = rInt := Int.toNat_of_nonneg hr0
  have hr_cop : Nat.Coprime r m.natAbs := by
    have hprim := S₂.col1_prim
    rw [isPrimitiveVec_fin2_iff_gcd, h2_eq] at hprim
    simpa [Int.gcd, ← hr_coe] using hprim
  refine ⟨r, hr_cop, by omega, A₁ * A₀, PairSol.ext ?_⟩
  rw [h2_eq, solRep_mat, hr_coe]

/-- Two canonical matrices `solRep m r hr` and `solRep m r' hr'` lie in the same `SL(2, ℤ)`
orbit if and only if `(r : ℤ) ≡ (r' : ℤ) [ZMOD m]` (`\ref{n1cozum}`). -/
theorem solRep_mem_orbit_iff {m : ℤ} {r r' : ℕ}
    (hr : Nat.Coprime r m.natAbs) (hr' : Nat.Coprime r' m.natAbs) :
    (∃ A : Matrix.SpecialLinearGroup (Fin 2) ℤ, A • solRep m r hr = solRep m r' hr') ↔
      (r : ℤ) ≡ (r' : ℤ) [ZMOD m] := by
  constructor
  · rintro ⟨A, hA⟩
    have hmat : A.1 * solMatrix m r = solMatrix m r' := congrArg PairSol.mat hA
    have h00 : A.1 0 0 = 1 := by
      have h := congrFun (congrFun hmat 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h; simpa using h
    have h01 : (r : ℤ) + A.1 0 1 * m = (r' : ℤ) := by
      have h := congrFun (congrFun hmat 0) 1
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h; simpa [h00] using h
    rw [Int.modEq_iff_dvd]; exact ⟨A.1 0 1, by linarith⟩
  · intro hmod
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod
    refine ⟨mkSL2 1 t 0 1 (by ring), PairSol.ext ?_⟩
    rw [pairSol_smul_mat, solRep_mat, solRep_mat]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mkSL2, Matrix.mul_apply, Fin.sum_univ_two]
    linarith

/-- Equivalence between `SL(2, ℤ)`-orbits on `PairSol m` and reduced residues
`{r : ℕ // r < m.natAbs ∧ Nat.Coprime r m.natAbs}` (`\ref{n1cozum}`). -/
noncomputable def pairSolQuotientEquiv {m : ℤ} (hm : m ≠ 0) :
    MulAction.orbitRel.Quotient (Matrix.SpecialLinearGroup (Fin 2) ℤ) (PairSol m) ≃
      { r : ℕ // r < m.natAbs ∧ Nat.Coprime r m.natAbs } := by
  classical
  let f : { r : ℕ // r < m.natAbs ∧ Nat.Coprime r m.natAbs } →
      MulAction.orbitRel.Quotient (Matrix.SpecialLinearGroup (Fin 2) ℤ) (PairSol m) :=
    fun r ↦ Quotient.mk _ (solRep m r.1 r.2.2)
  refine (Equiv.ofBijective f ⟨?_, ?_⟩).symm
  · rintro ⟨r₁, hr1_lt, hr1_cop⟩ ⟨r₂, hr2_lt, hr2_cop⟩ heq
    have hrel := Quotient.exact heq
    change (MulAction.orbitRel (Matrix.SpecialLinearGroup (Fin 2) ℤ) (PairSol m)) _ _ at hrel
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hrel
    have hdvd : (m.natAbs : ℤ) ∣ (r₁ : ℤ) - (r₂ : ℤ) :=
      Int.natAbs_dvd.mpr (Int.modEq_iff_dvd.mp ((solRep_mem_orbit_iff hr2_cop hr1_cop).mp hrel))
    have hsub : (r₁ : ℤ) - (r₂ : ℤ) = 0 := by
      by_contra hne
      have hdvd_nat : m.natAbs ∣ ((r₁ : ℤ) - (r₂ : ℤ)).natAbs := Int.natCast_dvd.mp hdvd
      have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdvd_nat
      omega
    exact Subtype.ext (Int.ofNat.inj (sub_eq_zero.mp hsub))
  · intro q
    induction q using Quotient.inductionOn with | h S =>
    obtain ⟨r, hr_cop, hr_lt, A, hA⟩ := exists_solRep_of_pairSol hm S
    refine ⟨⟨r, hr_lt, hr_cop⟩, Quotient.sound ?_⟩
    change (MulAction.orbitRel (Matrix.SpecialLinearGroup (Fin 2) ℤ) (PairSol m)) _ S
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]; exact ⟨A, hA⟩

/-- The number of `SL(2, ℤ)`-orbits of primitive solutions to `[p, q] · [r, s] = m` (`m ≠ 0`) is
`Nat.totient m.natAbs` (`\ref{n1cozum}`). -/
theorem card_pairSolQuotient {m : ℤ} (hm : m ≠ 0) :
    Nat.card (MulAction.orbitRel.Quotient (Matrix.SpecialLinearGroup (Fin 2) ℤ) (PairSol m)) =
      Nat.totient m.natAbs := by
  rw [Nat.card_congr (pairSolQuotientEquiv hm), Nat.totient_eq_card_lt_and_coprime]
  exact Nat.card_congr ⟨fun r ↦ ⟨r.1, r.2.1, r.2.2.symm⟩, fun r ↦ ⟨r.1, r.2.1, r.2.2.symm⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-! ### 3. Three Curves: Torus Criterion, Solution Set, and Forbidden Residues -/

/-- For a `3`-scheme with all entries nonzero, `\toz(\mathbf{m}; 2)` equals `0` if `2 ∤ g_{123}`,
`1` if `2 ∣ g_{123}` and `(⊛₂)` holds, and `2` if `2 ∣ g_{123}` and `(⊛₂)` fails. -/
theorem toz_two_three_eq {m : NScheme 3} (hnz : m.AllNonzero) :
    (¬ 2 ∣ g123 m → toz m 2 = 0) ∧
      (2 ∣ g123 m → HasCircledast2 m → toz m 2 = 1) ∧
      (2 ∣ g123 m → ¬ HasCircledast2 m → toz m 2 = 2) := by
  refine ⟨fun h2 ↦ toz_eq_zero_of_not m fun h ↦ h2 h.2.2.2, ?_⟩
  suffices hmain : 2 ∣ g123 m →
      (HasCircledast2 m → toz m 2 = 1) ∧ (¬ HasCircledast2 m → toz m 2 = 2) from
    ⟨fun h2 hc ↦ (hmain h2).1 hc, fun h2 hnc ↦ (hmain h2).2 hnc⟩
  intro h2
  have hg_pos : 0 < g123 m := by
    rw [g123_eq_of_le m le_rfl]
    exact Nat.pos_of_ne_zero fun h ↦
      NScheme.allNonzero_ne hnz (by decide : (0 : Fin 3) ≠ 1) (Int.gcd_eq_zero_iff.mp h).1
  have hg1 : 1 < g123 m := lt_of_lt_of_le (by decide) (Nat.le_of_dvd hg_pos h2)
  have hm02 : m 0 2 ≠ 0 := NScheme.allNonzero_ne hnz (by decide : (0 : Fin 3) ≠ 2)
  have hdvd2 : ((2 : ℕ) : ℤ) ^ 1 ∣ m 0 2 := by
    rw [pow_one, g123_eq_of_le m le_rfl] at *
    exact (Int.natCast_dvd.mpr h2).trans (Int.gcd_dvd_right _ _)
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv02_pos : 0 < padicValInt 2 (m 0 2) := by
    rcases (padicValInt_dvd_iff (p := 2) 1 (m 0 2)).mp hdvd2 with h0 | hle
    · exact absurd h0 hm02
    · omega
  have hcir : HasCircledast2 m ↔
      ¬ (padicValInt 2 (m 0 1) = padicValInt 2 (m 0 2) ∧
        padicValInt 2 (m 0 1) = padicValInt 2 (m 1 2)) := by
    rw [hasCircledast2_def]
    constructor
    · intro h heq
      have ht := h 0 1 2 (by decide) (by decide)
      rw [hasTripleCircledast2_def] at ht; exact ht heq
    · intro h i j k hij hjk
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk
      rwa [hasTripleCircledast2_def]
  rw [toz_def, Fin.sum_univ_three]
  have h0 : tozEntry m 2 0 = 0 := by simp [tozEntry_def, Nat.prime_two, hg1, h2]
  have h1 : tozEntry m 2 1 = 1 := by simp [tozEntry_def, Nat.prime_two, hg1, h2]
  have h2e : tozEntry m 2 2 =
      if padicValInt 2 (m 0 2) = padicValInt 2 (m 1 2) ∧
          padicValInt 2 (m 0 2) = padicValInt 2 (m 0 1) then 1 else 0 := by
    simp [tozEntry_def, Nat.prime_two, hg1, h2, hv02_pos]
  rw [h0, h1, h2e, zero_add]
  by_cases hc : padicValInt 2 (m 0 1) = padicValInt 2 (m 0 2) ∧
      padicValInt 2 (m 0 1) = padicValInt 2 (m 1 2)
  · have hnot : ¬ HasCircledast2 m := fun h ↦ hcir.mp h hc
    have hc' : padicValInt 2 (m 0 2) = padicValInt 2 (m 1 2) ∧
        padicValInt 2 (m 0 2) = padicValInt 2 (m 0 1) := ⟨hc.1.symm.trans hc.2, hc.1.symm⟩
    refine ⟨fun hy ↦ absurd hy hnot, fun _ ↦ ?_⟩
    rw [ite_eq_left hc']; norm_num
  · have hyes : HasCircledast2 m := hcir.mpr hc
    have hc' : ¬ (padicValInt 2 (m 0 2) = padicValInt 2 (m 1 2) ∧
        padicValInt 2 (m 0 2) = padicValInt 2 (m 0 1)) :=
      fun h ↦ hc ⟨h.2.symm, h.2.symm.trans h.1⟩
    refine ⟨fun _ ↦ ?_, fun hn ↦ absurd hyes hn⟩
    rw [ite_eq_right hc', add_zero]

/-- For a `3`-scheme with all entries nonzero, `HasCircledast m` (`\ref{circledast}`) holds if
and only if `2 ∣ g123 m → HasCircledast2 m` (`\ref{circledast2}`). -/
theorem hasCircledast_three_iff {m : NScheme 3} (hnz : m.AllNonzero) :
    HasCircledast m ↔ (2 ∣ g123 m → HasCircledast2 m) := by
  rw [hasCircledast_def]
  have hiff : (∀ p : ℕ, p.Prime → p < 3 → toz m p < (p : ℚ)) ↔ toz m 2 < (2 : ℚ) :=
    ⟨fun h ↦ h 2 Nat.prime_two (by decide), fun h p hp hlt ↦ by
      have : p = 2 := by have := hp.two_le; omega
      subst this; exact h⟩
  rw [hiff]
  obtain ⟨h0, h1, h2'⟩ := toz_two_three_eq hnz
  by_cases h2 : 2 ∣ g123 m
  · constructor
    · intro hlt _
      by_contra hnc
      rw [h2' h2 hnc] at hlt
      norm_num at hlt
    · intro h
      rw [h1 h2 (h h2)]
      norm_num
  · simp [h0 h2, h2]

private lemma three_reduced_props {m : NScheme 3} (htri : HasTriangle m) (hnz : m.AllNonzero) :
    let g := g123 m
    let m'12 := m 0 1 / (g : ℤ); let m'13 := m 0 2 / (g : ℤ); let m'23 := m 1 2 / (g : ℤ)
    0 < g ∧ (g : ℤ) * m'12 = m 0 1 ∧ (g : ℤ) * m'13 = m 0 2 ∧ (g : ℤ) * m'23 = m 1 2 ∧
      Int.gcd m'12 m'13 = 1 ∧ Int.gcd m'12 m'23 = 1 ∧ Int.gcd m'13 m'23 = 1 := by
  have hg_eq : g123 m = Int.gcd (m 0 1) (m 0 2) := g123_eq_of_le m le_rfl
  have hg_pos : 0 < g123 m := by
    rw [hg_eq]
    exact Nat.pos_of_ne_zero fun h ↦
      NScheme.allNonzero_ne hnz (by decide : (0 : Fin 3) ≠ 1) (Int.gcd_eq_zero_iff.mp h).1
  have htri3 := (hasTriangle_def m).mp htri 0 1 2 (by decide) (by decide)
  have hd12 : (g123 m : ℤ) ∣ m 0 1 := by rw [hg_eq]; exact Int.gcd_dvd_left _ _
  have hd13 : (g123 m : ℤ) ∣ m 0 2 := by rw [hg_eq]; exact Int.gcd_dvd_right _ _
  have hd23 : (g123 m : ℤ) ∣ m 1 2 := by rw [hg_eq, htri3.1]; exact Int.gcd_dvd_right _ _
  have hcop : ∀ {a b : ℤ}, Int.gcd a b = g123 m → (g123 m : ℤ) ∣ a → (g123 m : ℤ) ∣ b →
      Int.gcd (a / (g123 m : ℤ)) (b / (g123 m : ℤ)) = 1 := by
    intro a b hab ha hb
    have hmul : g123 m * Int.gcd (a / (g123 m : ℤ)) (b / (g123 m : ℤ)) = g123 m * 1 := by
      calc g123 m * Int.gcd (a / (g123 m : ℤ)) (b / (g123 m : ℤ))
          = Int.gcd ((g123 m : ℤ) * (a / (g123 m : ℤ)))
              ((g123 m : ℤ) * (b / (g123 m : ℤ))) := by
            rw [Int.gcd_mul_left, Int.natAbs_natCast]
        _ = g123 m * 1 := by rw [Int.mul_ediv_cancel' ha, Int.mul_ediv_cancel' hb, hab, mul_one]
    exact Nat.mul_left_cancel hg_pos hmul
  refine ⟨hg_pos, Int.mul_ediv_cancel' hd12, Int.mul_ediv_cancel' hd13,
    Int.mul_ediv_cancel' hd23, hcop hg_eq.symm hd12 hd13,
    hcop (hg_eq.trans htri3.1).symm hd12 hd23,
    hcop (hg_eq.trans (htri3.1.trans htri3.2)).symm hd13 hd23⟩

/-- Forbidden residue classes `u : ZMod p` for the parameter `κ` in `r₂ = x * m'₂₃ + κ * m'₁₂`
and `r₃ = y * m'₂₃ + κ * m'₁₃` modulo a prime `p ∣ g₁₂₃` (`\ref{herdurum}`). -/
def threeForbiddenMod (m : NScheme 3) (x y : ℤ) (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  let g : ℤ := (g123 m : ℤ)
  Finset.univ.filter fun u : ZMod p ↦
    ((x * (m 1 2 / g) : ℤ) : ZMod p) + u * ((m 0 1 / g : ℤ) : ZMod p) = 0 ∨
      ((y * (m 1 2 / g) : ℤ) : ZMod p) + u * ((m 0 2 / g : ℤ) : ZMod p) = 0

theorem mem_threeForbiddenMod_iff (m : NScheme 3) (x y : ℤ) (p : ℕ) [NeZero p] (κ : ℤ) :
    (κ : ZMod p) ∈ threeForbiddenMod m x y p ↔
      (p : ℤ) ∣ x * (m 1 2 / (g123 m : ℤ)) + κ * (m 0 1 / (g123 m : ℤ)) ∨
        (p : ℤ) ∣ y * (m 1 2 / (g123 m : ℤ)) + κ * (m 0 2 / (g123 m : ℤ)) := by
  simp only [threeForbiddenMod, Finset.mem_filter, Finset.mem_univ, true_and,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast; rfl

private lemma coprime_zmod_ne_zero {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (hcop : Int.gcd a b = 1) (ha : (p : ℤ) ∣ a) : (b : ZMod p) ≠ 0 := by
  rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hb
  have hg := Int.dvd_coe_gcd ha hb
  rw [hcop, Nat.cast_one] at hg
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hg)

private lemma zmod_mul_inv {p : ℕ} [NeZero p] (hp : p.Prime) {a : ZMod p} (ha : a ≠ 0) :
    a * a⁻¹ = 1 := by
  have ha0 : a.val ≠ 0 := fun h ↦ ha (by rw [← ZMod.natCast_zmod_val a, h, Nat.cast_zero])
  have hcop : Nat.Coprime a.val p :=
    (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ha0) (ZMod.val_lt a))).symm
  rw [ZMod.mul_inv_eq_gcd, hcop.gcd_eq_one, Nat.cast_one]

private lemma zmod_add_mul_eq_zero_iff {p : ℕ} [NeZero p] (hp : p.Prime) {a b u : ZMod p}
    (ha : a ≠ 0) : b + u * a = 0 ↔ u = -a⁻¹ * b := by
  have hinv : a * a⁻¹ = 1 := zmod_mul_inv hp ha
  constructor
  · intro h
    have h' : u * a = -b := eq_neg_of_add_eq_zero_right h
    calc u = (u * a) * a⁻¹ := by rw [mul_assoc, hinv, mul_one]
      _ = -a⁻¹ * b := by rw [h']; ring
  · rintro rfl
    calc b + (-a⁻¹ * b) * a = b * (1 - a * a⁻¹) := by ring
      _ = 0 := by rw [hinv, sub_self, mul_zero]

private lemma zmod_cancel_left {p : ℕ} [NeZero p] (hp : p.Prime) {a u : ZMod p} (ha : a ≠ 0) :
    u * a = 0 ↔ u = 0 :=
  ⟨fun h ↦ by calc u = (u * a) * a⁻¹ := by rw [mul_assoc, zmod_mul_inv hp ha, mul_one]
    _ = 0 := by rw [h, zero_mul], fun h ↦ by rw [h, zero_mul]⟩

private lemma zmod_not_dvd_mul_ne_zero {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) : (a : ZMod p) * (b : ZMod p) ≠ 0 := by
  rw [← Int.cast_mul, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact fun h ↦ ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h).elim ha hb

/-- Subcase (1) of `herdurum` (iii): if `p ∣ m'₁₂`, the unique forbidden residue mod `p` is
`-x * y * m'₂₃`. -/
theorem threeForbiddenMod_eq_singleton_one {m : NScheme 3} (htri : HasTriangle m)
    (hnz : m.AllNonzero) {p : ℕ} [NeZero p] (hp : p.Prime) {x y : ℤ}
    (hxy : x * (m 0 2 / (g123 m : ℤ)) - y * (m 0 1 / (g123 m : ℤ)) = 1)
    (hp12 : (p : ℤ) ∣ m 0 1 / (g123 m : ℤ)) :
    threeForbiddenMod m x y p = {-((x * y * (m 1 2 / (g123 m : ℤ)) : ℤ) : ZMod p)} := by
  obtain ⟨_, _, _, _, hcop1213, hcop1223, _⟩ := three_reduced_props htri hnz
  let m'12 := m 0 1 / (g123 m : ℤ); let m'13 := m 0 2 / (g123 m : ℤ)
  let m'23 := m 1 2 / (g123 m : ℤ)
  have hm12z : (m'12 : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp12
  have hm13nz : (m'13 : ZMod p) ≠ 0 := coprime_zmod_ne_zero hp hcop1213 hp12
  have hnd_x : ¬ (p : ℤ) ∣ x := fun hx ↦ by
    have h1 : (p : ℤ) ∣ 1 := hxy ▸ dvd_sub (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_right hp12 _)
    exact hp.not_dvd_one (Int.natCast_dvd.mp h1)
  have hnd_23 : ¬ (p : ℤ) ∣ m'23 :=
    fun h ↦ coprime_zmod_ne_zero hp hcop1223 hp12 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h)
  have hxy_z : (x : ZMod p) * (m'13 : ZMod p) = 1 := by
    have h := congrArg (Int.cast (R := ZMod p)) hxy; push_cast at h
    rwa [hm12z, mul_zero, sub_zero] at h
  ext u
  simp only [threeForbiddenMod, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  push_cast
  rw [hm12z, mul_zero, add_zero, or_iff_right (zmod_not_dvd_mul_ne_zero hp hnd_x hnd_23),
    zmod_add_mul_eq_zero_iff hp hm13nz]
  have hinv_eq : (m'13 : ZMod p)⁻¹ = (x : ZMod p) := by
    linear_combination -(m'13 : ZMod p)⁻¹ * hxy_z + (x : ZMod p) * zmod_mul_inv hp hm13nz
  rw [hinv_eq, show -(x : ZMod p) * ((y : ZMod p) * (m'23 : ZMod p)) =
    -((x : ZMod p) * (y : ZMod p) * (m'23 : ZMod p)) by ring]

/-- Subcase (2) of `herdurum` (iii): if `p ∣ m'₁₃`, the unique forbidden residue mod `p` is
`x * y * m'₂₃`. -/
theorem threeForbiddenMod_eq_singleton_two {m : NScheme 3} (htri : HasTriangle m)
    (hnz : m.AllNonzero) {p : ℕ} [NeZero p] (hp : p.Prime) {x y : ℤ}
    (hxy : x * (m 0 2 / (g123 m : ℤ)) - y * (m 0 1 / (g123 m : ℤ)) = 1)
    (hp13 : (p : ℤ) ∣ m 0 2 / (g123 m : ℤ)) :
    threeForbiddenMod m x y p = {((x * y * (m 1 2 / (g123 m : ℤ)) : ℤ) : ZMod p)} := by
  obtain ⟨_, _, _, _, hcop1213, _, hcop1323⟩ := three_reduced_props htri hnz
  let m'12 := m 0 1 / (g123 m : ℤ); let m'13 := m 0 2 / (g123 m : ℤ)
  let m'23 := m 1 2 / (g123 m : ℤ)
  have hm13z : (m'13 : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp13
  have hm12nz : (m'12 : ZMod p) ≠ 0 :=
    coprime_zmod_ne_zero hp (Int.gcd_comm _ _ ▸ hcop1213) hp13
  have hnd_y : ¬ (p : ℤ) ∣ y := fun hy ↦ by
    have h1 : (p : ℤ) ∣ 1 := hxy ▸ dvd_sub (dvd_mul_of_dvd_right hp13 _) (dvd_mul_of_dvd_left hy _)
    exact hp.not_dvd_one (Int.natCast_dvd.mp h1)
  have hnd_23 : ¬ (p : ℤ) ∣ m'23 :=
    fun h ↦ coprime_zmod_ne_zero hp hcop1323 hp13 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h)
  have hxy_z : -((y : ZMod p) * (m'12 : ZMod p)) = 1 := by
    have h := congrArg (Int.cast (R := ZMod p)) hxy; push_cast at h
    rwa [hm13z, mul_zero, zero_sub] at h
  ext u
  simp only [threeForbiddenMod, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  push_cast
  rw [hm13z, mul_zero, add_zero, or_iff_left (zmod_not_dvd_mul_ne_zero hp hnd_y hnd_23),
    zmod_add_mul_eq_zero_iff hp hm12nz]
  have hinv_eq : -(m'12 : ZMod p)⁻¹ = (y : ZMod p) := by
    linear_combination (m'12 : ZMod p)⁻¹ * hxy_z + (y : ZMod p) * zmod_mul_inv hp hm12nz
  rw [hinv_eq, show (y : ZMod p) * ((x : ZMod p) * (m'23 : ZMod p)) =
    (x : ZMod p) * (y : ZMod p) * (m'23 : ZMod p) by ring]

/-- Subcase (3) of `herdurum` (iii): if `p ∣ m'₂₃`, the unique forbidden residue mod `p` is `0`.
-/
theorem threeForbiddenMod_eq_singleton_three {m : NScheme 3} (htri : HasTriangle m)
    (hnz : m.AllNonzero) {p : ℕ} [NeZero p] (hp : p.Prime) (x y : ℤ)
    (hp23 : (p : ℤ) ∣ m 1 2 / (g123 m : ℤ)) :
    threeForbiddenMod m x y p = {0} := by
  obtain ⟨_, _, _, _, _, hcop1223, hcop1323⟩ := three_reduced_props htri hnz
  let m'12 := m 0 1 / (g123 m : ℤ); let m'13 := m 0 2 / (g123 m : ℤ)
  let m'23 := m 1 2 / (g123 m : ℤ)
  have hm23z : (m'23 : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp23
  have hm12nz : (m'12 : ZMod p) ≠ 0 := coprime_zmod_ne_zero hp (Int.gcd_comm _ _ ▸ hcop1223) hp23
  have hm13nz : (m'13 : ZMod p) ≠ 0 := coprime_zmod_ne_zero hp (Int.gcd_comm _ _ ▸ hcop1323) hp23
  ext u
  simp only [threeForbiddenMod, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  push_cast
  rw [hm23z, mul_zero, zero_add, mul_zero, zero_add,
    zmod_cancel_left hp hm12nz, zmod_cancel_left hp hm13nz, or_self]

/-- Subcase (4) of `herdurum` (iii): if `p ∤ m'₁₂ * m'₁₃ * m'₂₃`, there are two distinct
forbidden residues mod `p`, namely `-(m'₁₂)⁻¹ * x * m'₂₃` and `-(m'₁₃)⁻¹ * y * m'₂₃`. -/
theorem threeForbiddenMod_eq_pair_four {m : NScheme 3} {p : ℕ} [NeZero p] (hp : p.Prime)
    {x y : ℤ} (hxy : x * (m 0 2 / (g123 m : ℤ)) - y * (m 0 1 / (g123 m : ℤ)) = 1)
    (hnd : ¬ (p : ℤ) ∣ (m 0 1 / (g123 m : ℤ)) * (m 0 2 / (g123 m : ℤ)) *
      (m 1 2 / (g123 m : ℤ))) :
    let m'12 := m 0 1 / (g123 m : ℤ)
    let m'13 := m 0 2 / (g123 m : ℤ)
    let m'23 := m 1 2 / (g123 m : ℤ)
    let A : ZMod p := -(m'12 : ZMod p)⁻¹ * ((x * m'23 : ℤ) : ZMod p)
    let B : ZMod p := -(m'13 : ZMod p)⁻¹ * ((y * m'23 : ℤ) : ZMod p)
    A ≠ B ∧ threeForbiddenMod m x y p = {A, B} := by
  let m'12 := m 0 1 / (g123 m : ℤ); let m'13 := m 0 2 / (g123 m : ℤ)
  let m'23 := m 1 2 / (g123 m : ℤ)
  have hm12nz : (m'12 : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (fun h ↦ hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _))
  have hm13nz : (m'13 : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (fun h ↦ hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  have hm23nz : (m'23 : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (fun h ↦ hnd (dvd_mul_of_dvd_right h _))
  let A : ZMod p := -(m'12 : ZMod p)⁻¹ * ((x * m'23 : ℤ) : ZMod p)
  let B : ZMod p := -(m'13 : ZMod p)⁻¹ * ((y * m'23 : ℤ) : ZMod p)
  have hAB : A ≠ B := by
    intro heq
    have hxy_z : (x : ZMod p) * (m'13 : ZMod p) - (y : ZMod p) * (m'12 : ZMod p) = 1 := by
      have h := congrArg (Int.cast (R := ZMod p)) hxy; push_cast at h; exact h
    have hA : A * (m'12 : ZMod p) = -((x : ZMod p) * (m'23 : ZMod p)) := by
      dsimp only [A]; push_cast
      calc -(m'12 : ZMod p)⁻¹ * ((x : ZMod p) * (m'23 : ZMod p)) * (m'12 : ZMod p)
          = -((m'12 : ZMod p) * (m'12 : ZMod p)⁻¹) * ((x : ZMod p) * (m'23 : ZMod p)) := by ring
        _ = -((x : ZMod p) * (m'23 : ZMod p)) := by rw [zmod_mul_inv hp hm12nz, neg_one_mul]
    have hB : B * (m'13 : ZMod p) = -((y : ZMod p) * (m'23 : ZMod p)) := by
      dsimp only [B]; push_cast
      calc -(m'13 : ZMod p)⁻¹ * ((y : ZMod p) * (m'23 : ZMod p)) * (m'13 : ZMod p)
          = -((m'13 : ZMod p) * (m'13 : ZMod p)⁻¹) * ((y : ZMod p) * (m'23 : ZMod p)) := by ring
        _ = -((y : ZMod p) * (m'23 : ZMod p)) := by rw [zmod_mul_inv hp hm13nz, neg_one_mul]
    exact hm23nz <| by
      linear_combination -(m'23 : ZMod p) * hxy_z + (m'13 : ZMod p) * hA -
        (m'12 : ZMod p) * hB - (m'13 : ZMod p) * (m'12 : ZMod p) * heq
  refine ⟨hAB, ?_⟩
  ext u
  simp only [threeForbiddenMod, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  rw [zmod_add_mul_eq_zero_iff hp hm12nz, zmod_add_mul_eq_zero_iff hp hm13nz]

/-- Corollary `forbiddenno` (part 1): if `p ∣ m'₁₂ * m'₁₃ * m'₂₃`, there is exactly `1` forbidden
residue mod `p`. -/
theorem card_threeForbiddenMod_of_dvd {m : NScheme 3} (htri : HasTriangle m) (hnz : m.AllNonzero)
    {p : ℕ} [NeZero p] (hp : p.Prime) {x y : ℤ}
    (hxy : x * (m 0 2 / (g123 m : ℤ)) - y * (m 0 1 / (g123 m : ℤ)) = 1)
    (hdvd : (p : ℤ) ∣ (m 0 1 / (g123 m : ℤ)) * (m 0 2 / (g123 m : ℤ)) *
      (m 1 2 / (g123 m : ℤ))) :
    (threeForbiddenMod m x y p).card = 1 := by
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hp_prime.dvd_or_dvd hdvd with h123 | h23
  · rcases hp_prime.dvd_or_dvd h123 with h12 | h13
    · rw [threeForbiddenMod_eq_singleton_one htri hnz hp hxy h12, Finset.card_singleton]
    · rw [threeForbiddenMod_eq_singleton_two htri hnz hp hxy h13, Finset.card_singleton]
  · rw [threeForbiddenMod_eq_singleton_three htri hnz hp x y h23, Finset.card_singleton]

/-- Corollary `forbiddenno` (part 2): if `p ∤ m'₁₂ * m'₁₃ * m'₂₃`, there are `2` distinct
forbidden residues mod `p`. -/
theorem card_threeForbiddenMod_of_not_dvd {m : NScheme 3} {p : ℕ} [NeZero p] (hp : p.Prime)
    {x y : ℤ} (hxy : x * (m 0 2 / (g123 m : ℤ)) - y * (m 0 1 / (g123 m : ℤ)) = 1)
    (hnd : ¬ (p : ℤ) ∣ (m 0 1 / (g123 m : ℤ)) * (m 0 2 / (g123 m : ℤ)) *
      (m 1 2 / (g123 m : ℤ))) :
    (threeForbiddenMod m x y p).card = 2 := by
  obtain ⟨hne, heq⟩ := threeForbiddenMod_eq_pair_four hp hxy hnd
  rw [heq, Finset.card_pair hne]

private lemma sl2_det_mulVec (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (w₁ w₂ : Fin 2 → ℤ) :
    (A.1 *ᵥ w₁) 0 * (A.1 *ᵥ w₂) 1 - (A.1 *ᵥ w₁) 1 * (A.1 *ᵥ w₂) 0 =
      w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0 := by
  have hd : A.1.det = 1 := A.prop
  rw [Matrix.det_fin_two] at hd
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0) * hd

/-- `herdurum` part (ii): every primitive vector triple realizing `m : NScheme 3` is an
`SL(2, ℤ)`-image of `(![1, 0], ![r₂, m 0 1], ![r₃, m 0 2])` solving
`r₂ * m 0 2 - r₃ * m 0 1 = m 1 2`, and conversely. -/
theorem herdurum_sl2_normalForm (m : NScheme 3) (v : Fin 3 → Fin 2 → ℤ) :
    ((∀ i, IsPrimitiveVec (v i)) ∧
        ∀ i j, i < j → v i 0 * v j 1 - v i 1 * v j 0 = m i j) ↔
      ∃ (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (r₂ r₃ : ℤ),
        IsPrimitiveVec ![r₂, m 0 1] ∧ IsPrimitiveVec ![r₃, m 0 2] ∧
          r₂ * m 0 2 - r₃ * m 0 1 = m 1 2 ∧
          v 0 = A.1 *ᵥ ![1, 0] ∧ v 1 = A.1 *ᵥ ![r₂, m 0 1] ∧ v 2 = A.1 *ᵥ ![r₃, m 0 2] := by
  constructor
  · rintro ⟨hv, hdet⟩
    have hv0 := (isPrimitiveVec_fin2_iff_gcd _).mp (hv 0)
    let a := v 0 0; let b := v 0 1; let c := -Int.gcdB a b; let d := Int.gcdA a b
    have hbez : a * d - c * b = 1 := by
      have h := Int.gcd_eq_gcd_ab a b
      rw [show Int.gcd a b = 1 from hv0, Nat.cast_one] at h; linarith
    let A := mkSL2 a c b d hbez
    let u₁ := (A⁻¹).1 *ᵥ v 1; let u₂ := (A⁻¹).1 *ᵥ v 2
    have hA_inv : ∀ w : Fin 2 → ℤ, A.1 *ᵥ ((A⁻¹).1 *ᵥ w) = w := fun w ↦ by
      rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
    have hv0_eq : v 0 = A.1 *ᵥ ![1, 0] := by
      ext i; fin_cases i <;> simp [A, mkSL2, a, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hu0 : (A⁻¹).1 *ᵥ v 0 = ![1, 0] := by
      rw [hv0_eq, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
    have hu1_1 : u₁ 1 = m 0 1 := by
      have h01 := sl2_det_mulVec A⁻¹ (v 0) (v 1)
      rw [hu0, hdet 0 1 (by decide)] at h01
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, sub_zero] at h01
      exact h01
    have hu2_1 : u₂ 1 = m 0 2 := by
      have h02 := sl2_det_mulVec A⁻¹ (v 0) (v 2)
      rw [hu0, hdet 0 2 (by decide)] at h02
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, sub_zero] at h02
      exact h02
    have hu1_eq : u₁ = ![u₁ 0, m 0 1] := by ext i; fin_cases i <;> simp [hu1_1]
    have hu2_eq : u₂ = ![u₂ 0, m 0 2] := by ext i; fin_cases i <;> simp [hu2_1]
    have h12 : u₁ 0 * m 0 2 - u₂ 0 * m 0 1 = m 1 2 := by
      have h := sl2_det_mulVec A⁻¹ (v 1) (v 2)
      change u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 = _ at h
      rw [hu1_1, hu2_1, hdet 1 2 (by decide)] at h
      linear_combination h
    refine ⟨A, u₁ 0, u₂ 0, hu1_eq ▸ (hv 1).map_gl (slToGL A⁻¹),
      hu2_eq ▸ (hv 2).map_gl (slToGL A⁻¹), h12, hv0_eq,
      (hA_inv (v 1)).symm.trans (congrArg (A.1 *ᵥ ·) hu1_eq),
      (hA_inv (v 2)).symm.trans (congrArg (A.1 *ᵥ ·) hu2_eq)⟩
  · rintro ⟨A, r₂, r₃, hp₂, hp₃, h12, hv0, hv1, hv2⟩
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> dsimp
      · rw [hv0]; exact (isPrimitiveVec_of_eq_one 0 rfl).map_gl (slToGL A)
      · rw [hv1]; exact hp₂.map_gl (slToGL A)
      · rw [hv2]; exact hp₃.map_gl (slToGL A)
    · fin_cases i <;> fin_cases j <;> simp at hij <;> dsimp
      · rw [hv0, hv1, sl2_det_mulVec]; simp
      · rw [hv0, hv2, sl2_det_mulVec]; simp
      · rw [hv1, hv2, sl2_det_mulVec]; simp; linear_combination h12

private lemma int_gcd_coprime_mul {a b c : ℤ} (hab : Int.gcd a b = 1) (hac : Int.gcd a c = 1) :
    Int.gcd a (b * c) = 1 := by
  rw [Int.gcd_def, ← Nat.coprime_iff_gcd_eq_one, Int.natAbs_mul]
  rw [Int.gcd_def, ← Nat.coprime_iff_gcd_eq_one] at hab hac
  exact hab.mul_right hac

private lemma int_gcd_coprime_dvd_right {a b c : ℤ} (h : Int.gcd a (b * c) = 1) :
    Int.gcd a b = 1 := by
  rw [Int.gcd_def, ← Nat.coprime_iff_gcd_eq_one, Int.natAbs_mul] at h
  rw [Int.gcd_def, ← Nat.coprime_iff_gcd_eq_one]
  exact h.coprime_dvd_right (dvd_mul_right _ _)

/-- `herdurum` part (iii): characterization of admissible `(r₂, r₃)` via `κ` and
`threeForbiddenMod`, together with the congruences `r₂ * m'₁₃ ≡ m'₂₃ [ZMOD m'₁₂]` and
`r₃ * (-m'₁₂) ≡ m'₂₃ [ZMOD m'₁₃]`. -/
theorem herdurum_param_iff {m : NScheme 3} (htri : HasTriangle m) (hnz : m.AllNonzero)
    {x y : ℤ} (hxy : x * (m 0 2 / (g123 m : ℤ)) - y * (m 0 1 / (g123 m : ℤ)) = 1)
    (r₂ r₃ : ℤ) :
    (r₂ * m 0 2 - r₃ * m 0 1 = m 1 2 ∧
        IsPrimitiveVec ![r₂, m 0 1] ∧ IsPrimitiveVec ![r₃, m 0 2]) ↔
      ∃ κ : ℤ,
        r₂ = x * (m 1 2 / (g123 m : ℤ)) + κ * (m 0 1 / (g123 m : ℤ)) ∧
        r₃ = y * (m 1 2 / (g123 m : ℤ)) + κ * (m 0 2 / (g123 m : ℤ)) ∧
        r₂ * (m 0 2 / (g123 m : ℤ)) ≡ m 1 2 / (g123 m : ℤ) [ZMOD m 0 1 / (g123 m : ℤ)] ∧
        r₃ * (-(m 0 1 / (g123 m : ℤ))) ≡ m 1 2 / (g123 m : ℤ) [ZMOD m 0 2 / (g123 m : ℤ)] ∧
        ∀ (p : ℕ) [NeZero p], p.Prime → p ∣ g123 m → (κ : ZMod p) ∉ threeForbiddenMod m x y p := by
  obtain ⟨hg_pos, hm12, hm13, hm23, hcop1213, hcop1223, hcop1323⟩ := three_reduced_props htri hnz
  let g := g123 m; let m'12 := m 0 1 / (g : ℤ); let m'13 := m 0 2 / (g : ℤ)
  let m'23 := m 1 2 / (g : ℤ)
  have htri_int : Int.gcd (m 0 2) (m 0 1) = Int.gcd (m 0 1) (m 1 2) ∧
      Int.gcd (m 0 1) (m 1 2) = Int.gcd (m 0 2) (m 1 2) := by
    have ht := (hasTriangle_def m).mp htri 0 1 2 (by decide) (by decide); rwa [Int.gcd_comm]
  have hg_eq : Int.gcd (m 0 2) (m 0 1) = g := by
    change Int.gcd (m 0 2) (m 0 1) = g123 m
    rw [Int.gcd_comm]; exact (g123_eq_of_le m le_rfl).symm
  have hpar : r₂ * m 0 2 - r₃ * m 0 1 = m 1 2 ↔
      ∃ κ : ℤ, r₂ = x * m'23 + κ * m'12 ∧ r₃ = y * m'23 + κ * m'13 := by
    have h := paramsoln (m := m 1 2) (s := m 0 2) (q := m 0 1) (x := x) (y := y)
      htri_int (by simpa [hg_eq] using hxy) r₂ r₃
    simpa [hg_eq, m'12, m'13, m'23] using h
  have hcop_x : Int.gcd x m'12 = 1 := by
    have hd : ((Int.gcd x m'12 : ℕ) : ℤ) ∣ 1 := by
      rw [← hxy]; exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
    exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hd)
  have hcop_y : Int.gcd y m'13 = 1 := by
    have hd : ((Int.gcd y m'13 : ℕ) : ℤ) ∣ 1 := by
      rw [← hxy]; exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
    exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hd)
  have hprim_iff : ∀ κ : ℤ,
      let r2 := x * m'23 + κ * m'12; let r3 := y * m'23 + κ * m'13
      (IsPrimitiveVec ![r2, m 0 1] ∧ IsPrimitiveVec ![r3, m 0 2]) ↔
        ∀ (p : ℕ) [NeZero p], p.Prime → p ∣ g → (κ : ZMod p) ∉ threeForbiddenMod m x y p := by
    intro κ r2 r3
    rw [isPrimitiveVec_fin2_iff_gcd, isPrimitiveVec_fin2_iff_gcd]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcop_r2_red : Int.gcd r2 m'12 = 1 := by
      rw [show r2 = x * m'23 + κ * m'12 from rfl, Int.gcd_add_mul_right_left]
      rw [Int.gcd_comm] at hcop_x ⊢; exact int_gcd_coprime_mul hcop_x hcop1223
    have hcop_r3_red : Int.gcd r3 m'13 = 1 := by
      rw [show r3 = y * m'23 + κ * m'13 from rfl, Int.gcd_add_mul_right_left]
      rw [Int.gcd_comm] at hcop_y ⊢; exact int_gcd_coprime_mul hcop_y hcop1323
    have hgcd_g : (Int.gcd r2 (m 0 1) = 1 ∧ Int.gcd r3 (m 0 2) = 1) ↔
        (Int.gcd r2 (g : ℤ) = 1 ∧ Int.gcd r3 (g : ℤ) = 1) := by
      rw [← hm12, ← hm13]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨int_gcd_coprime_dvd_right h1, int_gcd_coprime_dvd_right h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨int_gcd_coprime_mul h1 hcop_r2_red, int_gcd_coprime_mul h2 hcop_r3_red⟩⟩
    rw [hgcd_g]
    constructor
    · rintro ⟨h1, h2⟩ p _ hp hpg
      rw [mem_threeForbiddenMod_iff]
      rintro (hd | hd)
      · have hg_dvd := Int.dvd_coe_gcd hd (Int.natCast_dvd_natCast.mpr hpg)
        rw [h1, Nat.cast_one] at hg_dvd; exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hg_dvd)
      · have hg_dvd := Int.dvd_coe_gcd hd (Int.natCast_dvd_natCast.mpr hpg)
        rw [h2, Nat.cast_one] at hg_dvd; exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hg_dvd)
    · intro hall
      have h_no_prime : ∀ {z : ℤ},
          (∀ p : ℕ, p.Prime → p ∣ g → ¬ (p : ℤ) ∣ z) → Int.gcd z (g : ℤ) = 1 := by
        intro z hz; by_contra hne
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        exact hz p hp (Nat.dvd_trans hpd (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right z (g : ℤ))))
          ((Int.natCast_dvd_natCast.mpr hpd).trans (Int.gcd_dvd_left z (g : ℤ)))
      refine ⟨h_no_prime fun p hp hpg hpd ↦ ?_, h_no_prime fun p hp hpg hpd ↦ ?_⟩
      · have _ : NeZero p := ⟨hp.ne_zero⟩
        exact hall p hp hpg ((mem_threeForbiddenMod_iff m x y p κ).mpr (Or.inl hpd))
      · have _ : NeZero p := ⟨hp.ne_zero⟩
        exact hall p hp hpg ((mem_threeForbiddenMod_iff m x y p κ).mpr (Or.inr hpd))
  constructor
  · rintro ⟨heq, hp2, hp3⟩
    obtain ⟨κ, hr2, hr3⟩ := hpar.mp heq
    have hm1 : (x * m'23 + κ * m'12) * m'13 ≡ m'23 [ZMOD m'12] := by
      rw [Int.modEq_iff_dvd]; refine ⟨-(y * m'23 + κ * m'13), ?_⟩; linear_combination -m'23 * hxy
    have hm2 : (y * m'23 + κ * m'13) * (-m'12) ≡ m'23 [ZMOD m'13] := by
      rw [Int.modEq_iff_dvd]; refine ⟨x * m'23 + κ * m'12, ?_⟩; linear_combination -m'23 * hxy
    exact ⟨κ, hr2, hr3, hr2 ▸ hm1, hr3 ▸ hm2, (hprim_iff κ).mp ⟨hr2 ▸ hp2, hr3 ▸ hp3⟩⟩
  · rintro ⟨κ, hr2, hr3, _, _, hc⟩
    exact ⟨hpar.mpr ⟨κ, hr2, hr3⟩, by simpa [hr2, hr3] using (hprim_iff κ).mpr hc⟩

private lemma two_dvd_prod_reduced_iff_hasCircledast2 {m : NScheme 3} (htri : HasTriangle m)
    (hnz : m.AllNonzero) :
    (2 : ℤ) ∣ (m 0 1 / (g123 m : ℤ)) * (m 0 2 / (g123 m : ℤ)) * (m 1 2 / (g123 m : ℤ)) ↔
      HasCircledast2 m := by
  obtain ⟨hg_pos, hm12, hm13, hm23, _⟩ := three_reduced_props htri hnz
  let g := g123 m; let m'12 := m 0 1 / (g : ℤ); let m'13 := m 0 2 / (g : ℤ)
  let m'23 := m 1 2 / (g : ℤ)
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2p : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  have hg_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg_pos.ne'
  have h01_ne : m 0 1 ≠ 0 := NScheme.allNonzero_ne hnz (by decide : (0 : Fin 3) ≠ 1)
  have h02_ne : m 0 2 ≠ 0 := NScheme.allNonzero_ne hnz (by decide : (0 : Fin 3) ≠ 2)
  have h12_ne : m 1 2 ≠ 0 := NScheme.allNonzero_ne hnz (by decide : (1 : Fin 3) ≠ 2)
  have hnot_prod : ¬ (2 : ℤ) ∣ m'12 * m'13 * m'23 ↔
      ¬ (2 : ℤ) ∣ m'12 ∧ ¬ (2 : ℤ) ∣ m'13 ∧ ¬ (2 : ℤ) ∣ m'23 :=
    ⟨fun h ↦ ⟨fun h1 ↦ h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _),
      fun h2 ↦ h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2 _) _),
      fun h3 ↦ h (dvd_mul_of_dvd_right h3 _)⟩,
     fun ⟨h1, h2, h3⟩ hmul ↦ by
      rcases h2p.dvd_or_dvd hmul with h123 | hm3
      · rcases h2p.dvd_or_dvd h123 with hm1 | hm2 <;> [exact h1 hm1; exact h2 hm2]
      · exact h3 hm3⟩
  have hcir : ¬ HasCircledast2 m ↔
      padicValInt 2 (m 0 1) = padicValInt 2 (m 0 2) ∧
        padicValInt 2 (m 0 1) = padicValInt 2 (m 1 2) := by
    rw [hasCircledast2_def]; push Not
    constructor
    · rintro ⟨i, j, k, hij, hjk, hfail⟩
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk
      rwa [hasTripleCircledast2_def, not_not] at hfail
    · intro h; refine ⟨0, 1, 2, by decide, by decide, ?_⟩; rwa [hasTripleCircledast2_def, not_not]
  rw [← not_iff_not, hnot_prod, hcir]
  constructor
  · rintro ⟨hnd1, hnd2, hnd3⟩
    have hv_eq : ∀ {z z' : ℤ}, z ≠ 0 → (g : ℤ) * z' = z → ¬ (2 : ℤ) ∣ z' →
        padicValInt 2 z = padicValInt 2 (g : ℤ) := by
      intro z z' hz hmul hnd
      have hz' : z' ≠ 0 := fun h0 ↦ hz (by rw [← hmul, h0, mul_zero])
      rw [← hmul, padicValInt.mul hg_ne hz', padicValInt.eq_zero_of_not_dvd hnd, add_zero]
    have e1 := hv_eq h01_ne hm12 hnd1
    have e2 := hv_eq h02_ne hm13 hnd2
    have e3 := hv_eq h12_ne hm23 hnd3
    exact ⟨e1.trans e2.symm, e1.trans e3.symm⟩
  · rintro ⟨hv12, hv13⟩
    let v := padicValInt 2 (m 0 1)
    have hpow_g : ((2 : ℕ) : ℤ) ^ v ∣ (g : ℤ) := by
      change ((2 : ℕ) : ℤ) ^ v ∣ (g123 m : ℤ)
      rw [g123_eq_of_le m le_rfl]
      refine Int.dvd_coe_gcd (padicValInt_dvd (m 0 1)) ?_
      change ((2 : ℕ) : ℤ) ^ (padicValInt 2 (m 0 1)) ∣ m 0 2
      rw [hv12]; exact padicValInt_dvd (m 0 2)
    have hv_le : v ≤ padicValInt 2 (g : ℤ) :=
      ((padicValInt_dvd_iff (p := 2) v (g : ℤ)).mp hpow_g).resolve_left hg_ne
    have hnot_zero : ∀ {z z' : ℤ}, z ≠ 0 → (g : ℤ) * z' = z → padicValInt 2 z = v →
        ¬ (2 : ℤ) ∣ z' := by
      intro z z' hz hmul hvz hdiv
      have hz' : z' ≠ 0 := fun h0 ↦ hz (by rw [← hmul, h0, mul_zero])
      have hval : padicValInt 2 z = padicValInt 2 (g : ℤ) + padicValInt 2 z' := by
        rw [← hmul, padicValInt.mul hg_ne hz']
      have hpos : 1 ≤ padicValInt 2 z' :=
        ((padicValInt_dvd_iff (p := 2) 1 z').mp (by simpa using hdiv)).resolve_left hz'
      omega
    exact ⟨hnot_zero h01_ne hm12 rfl, hnot_zero h02_ne hm13 hv12.symm,
      hnot_zero h12_ne hm23 hv13.symm⟩

/-- `herdurum` part (i): a `3`-scheme with all entries nonzero is torus-realizable if and only if
it satisfies `HasTriangle` (`△`) and `HasCircledast` (`⊛`). -/
theorem realizableOnTorus_three_iff {m : NScheme 3} (hnz : m.AllNonzero) :
    RealizableOnTorus m ↔ HasTriangle m ∧ HasCircledast m := by
  constructor
  · intro hm
    have htri : HasTriangle m := hm.hasTriangle hnz
    refine ⟨htri, (hasCircledast_three_iff hnz).mpr fun h2 ↦ ?_⟩
    obtain ⟨v, hv, hdet⟩ := exists_primitive_vectors_of_realizableOnTorus (by decide) hm hnz
    obtain ⟨_, r₂, r₃, hp₂, hp₃, h12, _⟩ := (herdurum_sl2_normalForm m v).mp ⟨hv, hdet⟩
    obtain ⟨_, _, _, _, hcop1213, _, _⟩ := three_reduced_props htri hnz
    let m'12 := m 0 1 / (g123 m : ℤ); let m'13 := m 0 2 / (g123 m : ℤ)
    let x := Int.gcdA m'13 m'12; let y := -Int.gcdB m'13 m'12
    have hxy : x * m'13 - y * m'12 = 1 := by
      have h := Int.gcd_eq_gcd_ab m'13 m'12
      rw [Int.gcd_comm, hcop1213, Nat.cast_one] at h; linarith
    obtain ⟨κ, _, _, _, _, hforb⟩ := (herdurum_param_iff htri hnz hxy r₂ r₃).mp ⟨h12, hp₂, hp₃⟩
    have _ : NeZero 2 := ⟨by decide⟩
    have hnot := hforb 2 Nat.prime_two h2
    by_contra hnot_cir
    have hnd : ¬ (2 : ℤ) ∣ m'12 * m'13 * (m 1 2 / (g123 m : ℤ)) :=
      (two_dvd_prod_reduced_iff_hasCircledast2 htri hnz).mp.mt hnot_cir
    have hcard := card_threeForbiddenMod_of_not_dvd Nat.prime_two hxy hnd
    have huniv : threeForbiddenMod m x y 2 = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [ZMod.card] using hcard)
    exact hnot (huniv ▸ Finset.mem_univ _)
  · rintro ⟨htri, hcir⟩
    have hcir2 : 2 ∣ g123 m → HasCircledast2 m := (hasCircledast_three_iff hnz).mp hcir
    obtain ⟨hg_pos, _, _, _, hcop1213, _, _⟩ := three_reduced_props htri hnz
    let m'12 := m 0 1 / (g123 m : ℤ); let m'13 := m 0 2 / (g123 m : ℤ)
    let m'23 := m 1 2 / (g123 m : ℤ)
    let x := Int.gcdA m'13 m'12; let y := -Int.gcdB m'13 m'12
    have hxy : x * m'13 - y * m'12 = 1 := by
      have h := Int.gcd_eq_gcd_ab m'13 m'12
      rw [Int.gcd_comm, hcop1213, Nat.cast_one] at h; linarith
    have hex_res : ∀ p ∈ (g123 m).primeFactors, ∃ u : ℕ, u < p ∧
        ∀ [NeZero p], ((u : ℤ) : ZMod p) ∉ threeForbiddenMod m x y p := by
      intro p hp_mem
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hpd : p ∣ g123 m := Nat.dvd_of_mem_primeFactors hp_mem
      have _ : NeZero p := ⟨hp.ne_zero⟩
      have hlt : (threeForbiddenMod m x y p).card < p := by
        by_cases hp2 : p = 2
        · subst hp2
          have hdvd := (two_dvd_prod_reduced_iff_hasCircledast2 htri hnz).mpr (hcir2 hpd)
          rw [card_threeForbiddenMod_of_dvd htri hnz Nat.prime_two hxy hdvd]; decide
        · have hp3 : 3 ≤ p := by have := hp.two_le; omega
          have hle : (threeForbiddenMod m x y p).card ≤ 2 := by
            by_cases hdvd : (p : ℤ) ∣ m'12 * m'13 * m'23
            · rw [card_threeForbiddenMod_of_dvd htri hnz hp hxy hdvd]; decide
            · rw [card_threeForbiddenMod_of_not_dvd hp hxy hdvd]
          omega
      have hne : (Finset.univ \ threeForbiddenMod m x y p).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hcard_le := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        rw [Finset.card_univ, ZMod.card] at hcard_le; omega
      obtain ⟨u, hu⟩ := hne; rw [Finset.mem_sdiff] at hu
      refine ⟨u.val, ZMod.val_lt u, fun {_} ↦ ?_⟩
      simpa [Subsingleton.elim ‹NeZero p› (inferInstanceAs (NeZero p))] using hu.2
    classical
    let a : ℕ → ℕ := fun p ↦ if hp : p ∈ (g123 m).primeFactors then (hex_res p hp).choose else 0
    have hnz_pf : ∀ p ∈ (g123 m).primeFactors, p ≠ 0 := fun p hp ↦
      (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hcop_pf : Set.Pairwise (g123 m).primeFactors (Function.onFun Nat.Coprime fun p ↦ p) :=
      fun p hp q hq hpq ↦ (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq
    obtain ⟨κ, hκ⟩ := Nat.chineseRemainderOfFinset a id (g123 m).primeFactors hnz_pf hcop_pf
    let r₂ := x * m'23 + (κ : ℤ) * m'12; let r₃ := y * m'23 + (κ : ℤ) * m'13
    have hcond : ∀ (p : ℕ) [NeZero p], p.Prime → p ∣ g123 m →
        ((κ : ℤ) : ZMod p) ∉ threeForbiddenMod m x y p := by
      intro p _ hp hpg
      have hp_mem : p ∈ (g123 m).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpg, hg_pos.ne'⟩
      have hcast : ((κ : ℤ) : ZMod p) = ((a p : ℤ) : ZMod p) := by
        simpa [ZMod.natCast_eq_natCast_iff] using hκ p hp_mem
      rw [hcast]; dsimp only [a]; rw [dite_eq_left hp_mem]
      exact (hex_res p hp_mem).choose_spec.2
    obtain ⟨h12, hp₂, hp₃⟩ :=
      (herdurum_param_iff htri hnz hxy r₂ r₃).mpr ⟨κ, rfl, rfl,
        (by rw [Int.modEq_iff_dvd]; refine ⟨-r₃, ?_⟩; linear_combination -m'23 * hxy),
        (by rw [Int.modEq_iff_dvd]; refine ⟨r₂, ?_⟩; linear_combination -m'23 * hxy),
        hcond⟩
    let v : Fin 3 → Fin 2 → ℤ := ![![1, 0], ![r₂, m 0 1], ![r₃, m 0 2]]
    have hv_ok := (herdurum_sl2_normalForm m v).mpr
      ⟨1, r₂, r₃, hp₂, hp₃, h12, by simp [v], by simp [v], by simp [v]⟩
    exact realizableOnTorus_of_vectors m v (fun i ↦ Or.inr (hv_ok.1 i)) hv_ok.2

/-- Equivalent formulation of `herdurum` part (i) in terms of `HasTriangle` and
`2 ∣ g123 m → HasCircledast2 m`. -/
theorem realizableOnTorus_three_iff_circledast2 {m : NScheme 3} (hnz : m.AllNonzero) :
    RealizableOnTorus m ↔ HasTriangle m ∧ (2 ∣ g123 m → HasCircledast2 m) := by
  rw [realizableOnTorus_three_iff hnz, hasCircledast_three_iff hnz]

/-! ### 4. Coprime Shifts and Genus Two Realizability of `3`-Schemes -/

/-- Repaired coprime-shift lemma (`kesisen.tex:603-608`) with negative witness when `a ≠ b`:
if `a ≡ b [ZMOD 2]`, `a ≠ b`, and `c ≠ 0`, there exists `κ < 0` making `a - κ`, `b - κ`, `c`
pairwise coprime. -/
theorem lemma_coprime_shift_neg {a b c : ℤ} (ha : a ≡ b [ZMOD 2]) (hab : a ≠ b) (hc : c ≠ 0) :
    ∃ κ : ℤ, κ < 0 ∧ Int.gcd (a - κ) (b - κ) = 1 ∧ Int.gcd (a - κ) c = 1 ∧
      Int.gcd (b - κ) c = 1 := by
  let n : ℕ := c.natAbs * (a - b).natAbs
  have hn0 : n ≠ 0 := mul_ne_zero (Int.natAbs_ne_zero.mpr hc)
    (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hab))
  have hex : ∀ p ∈ n.primeFactors, ∃ u : ZMod p, u ≠ (a : ZMod p) ∧ u ≠ (b : ZMod p) := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have _ : NeZero p := ⟨hp.ne_zero⟩
    by_cases hp2 : p = 2
    · subst hp2
      refine ⟨1 + (a : ZMod 2), fun h ↦ one_ne_zero (by linear_combination h : (1 : ZMod 2) = 0),
        ?_⟩
      rw [← (ZMod.intCast_eq_intCast_iff a b 2).mpr ha]
      exact fun h ↦ one_ne_zero (by linear_combination h : (1 : ZMod 2) = 0)
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hcard : ({(a : ZMod p), (b : ZMod p)} : Finset (ZMod p)).card < p :=
        Finset.card_le_two.trans_lt (by omega)
      have hne : (Finset.univ \ ({(a : ZMod p), (b : ZMod p)} : Finset (ZMod p))).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hc := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        rw [Finset.card_univ, ZMod.card] at hc; omega
      obtain ⟨u, hu⟩ := hne
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      exact ⟨u, hu.2.1, hu.2.2⟩
  classical
  let f : ℕ → ℕ := fun p ↦ if hp : p ∈ n.primeFactors then (hex p hp).choose.val else 0
  have hnz_pf : ∀ p ∈ n.primeFactors, p ≠ 0 := fun p hp ↦
    (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hcop_pf : Set.Pairwise n.primeFactors (Function.onFun Nat.Coprime fun p ↦ p) :=
    fun p hp q hq hpq ↦ (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq
  obtain ⟨κ₀, hκ₀⟩ := Nat.chineseRemainderOfFinset f id n.primeFactors hnz_pf hcop_pf
  let M : ℕ := ∏ p ∈ n.primeFactors, p
  have hM_pos : 0 < M := Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  let κ : ℤ := (κ₀ : ℤ) - ((κ₀ + 1 : ℕ) : ℤ) * (M : ℤ)
  have hκ_neg : κ < 0 := by
    have hM1 : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM_pos
    have hmul : (κ₀ : ℤ) + 1 ≤ ((κ₀ : ℤ) + 1) * (M : ℤ) := le_mul_of_one_le_right (by omega) hM1
    dsimp only [κ]; push_cast; linarith
  have hκ_not : ∀ p : ℕ, p.Prime → p ∣ n → ¬ (p : ℤ) ∣ (a - κ) ∧ ¬ (p : ℤ) ∣ (b - κ) := by
    intro p hp hpn
    have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
    have _ : NeZero p := ⟨hp.ne_zero⟩
    have hM0 : (M : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff M p).mpr (Finset.dvd_prod_of_mem _ hp_mem)
    have hκ_zmod : (κ : ZMod p) = (hex p hp_mem).choose := by
      dsimp only [κ]; push_cast; rw [hM0, mul_zero, sub_zero]
      have hcast : (κ₀ : ZMod p) = (f p : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hκ₀ p hp_mem)
      rw [hcast]; dsimp only [f]; rw [dite_eq_left hp_mem]; exact ZMod.natCast_zmod_val _
    have hspec := (hex p hp_mem).choose_spec
    constructor
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hκ_zmod]
      exact fun h0 ↦ hspec.1 (sub_eq_zero.mp h0).symm
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hκ_zmod]
      exact fun h0 ↦ hspec.2 (sub_eq_zero.mp h0).symm
  have hgcd_one : ∀ {u v : ℤ},
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ u → (p : ℤ) ∣ v → False) → Int.gcd u v = 1 := by
    intro u v h; by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    exact h p hp ((Int.natCast_dvd_natCast.mpr hpd).trans (Int.gcd_dvd_left _ _))
      ((Int.natCast_dvd_natCast.mpr hpd).trans (Int.gcd_dvd_right _ _))
  refine ⟨κ, hκ_neg, hgcd_one fun p hp hpa hpb ↦ ?_, hgcd_one fun p hp hpa hpc ↦ ?_,
      hgcd_one fun p hp hpb hpc ↦ ?_⟩
  · exact (hκ_not p hp (dvd_mul_of_dvd_right
      (Int.natCast_dvd.mp (by simpa using dvd_sub hpa hpb)) _)).1 hpa
  · exact (hκ_not p hp (dvd_mul_of_dvd_left (Int.natCast_dvd.mp hpc) _)).1 hpa
  · exact (hκ_not p hp (dvd_mul_of_dvd_left (Int.natCast_dvd.mp hpc) _)).2 hpb

/-- Repaired coprime-shift lemma (`kesisen.tex:603-608`): if `a ≡ b [ZMOD 2]` and `c ≠ 0`, there
exists `κ : ℤ` such that `a - κ`, `b - κ`, `c` are pairwise coprime. -/
theorem lemma_coprime_shift {a b c : ℤ} (ha : a ≡ b [ZMOD 2]) (hc : c ≠ 0) :
    ∃ κ : ℤ, Int.gcd (a - κ) (b - κ) = 1 ∧ Int.gcd (a - κ) c = 1 ∧
      Int.gcd (b - κ) c = 1 := by
  by_cases hab : a = b
  · subst hab; refine ⟨a - 1, ?_, ?_, ?_⟩ <;> simp
  · obtain ⟨κ, _, h1, h2, h3⟩ := lemma_coprime_shift_neg ha hab hc; exact ⟨κ, h1, h2, h3⟩

/-- Every `3`-scheme decomposes as a sum `m₁ + m₂` of two torus-realizable `3`-schemes. -/
theorem exists_add_realizableOnTorus_three (m : NScheme 3) :
    ∃ m₁ m₂ : NScheme 3, RealizableOnTorus m₁ ∧ RealizableOnTorus m₂ ∧ m = m₁ + m₂ := by
  let a := m 0 1; let b := m 0 2; let c := m 1 2
  have hm_eq : m = NScheme.scheme3 a b c := by
    ext i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> rfl
  by_cases hc : c = 0
  · refine ⟨NScheme.scheme3 b b 0, NScheme.scheme3 (a - b) 0 0,
      realizableOnTorus_scheme3_a_a_zero b,
      (realizableOnTorus_scheme3_ab0_iff (a - b) 0).mpr (Or.inr (Or.inl rfl)), ?_⟩
    rw [hm_eq, hc]; ext i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · by_cases hb : b = 0
    · refine ⟨NScheme.scheme3 c 0 c, NScheme.scheme3 (a - c) 0 0,
        realizableOnTorus_scheme3_of_vecs c 0 c ![1, 0] ![1, c] ![-1, 0]
          (Or.inr (isPrimitiveVec_of_eq_one 0 rfl)) (Or.inr (isPrimitiveVec_of_eq_one 0 rfl))
          (Or.inr (isPrimitiveVec_of_eq_neg_one 0 rfl)) (by simp) (by simp) (by simp),
        (realizableOnTorus_scheme3_ab0_iff (a - c) 0).mpr (Or.inr (Or.inl rfl)), ?_⟩
      rw [hm_eq, hb]; ext i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · by_cases ha : a = 0
      · refine ⟨NScheme.scheme3 0 b b, NScheme.scheme3 0 0 (c - b),
          realizableOnTorus_scheme3_of_vecs 0 b b ![1, 0] ![1, 0] ![1, b]
            (Or.inr (isPrimitiveVec_of_eq_one 0 rfl)) (Or.inr (isPrimitiveVec_of_eq_one 0 rfl))
            (Or.inr (isPrimitiveVec_of_eq_one 0 rfl)) (by simp) (by simp) (by simp),
          realizableOnTorus_scheme3_of_vecs 0 0 (c - b) 0 ![1, 0] ![1, c - b]
            (Or.inl rfl) (Or.inr (isPrimitiveVec_of_eq_one 0 rfl))
            (Or.inr (isPrimitiveVec_of_eq_one 0 rfl)) (by simp) (by simp) (by simp), ?_⟩
        rw [hm_eq, ha]; ext i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · have hbase : ∀ m₀ : NScheme 3, m₀.AllNonzero → m₀ 0 1 ≡ m₀ 0 2 [ZMOD 2] →
            ∃ m₁ m₂ : NScheme 3, RealizableOnTorus m₁ ∧ RealizableOnTorus m₂ ∧ m₀ = m₁ + m₂ := by
          intro m₀ hnz₀ hmod
          obtain ⟨κ, h12, h13, h23⟩ :=
            lemma_coprime_shift hmod (NScheme.allNonzero_ne hnz₀ (by decide : (1 : Fin 3) ≠ 2))
          have hnz_sub : ∀ {x y : ℤ}, x ≡ y [ZMOD 2] → Int.gcd x y = 1 → x ≠ 0 := by
            intro x y hxy hg h0; subst h0
            rw [Int.gcd_zero_left] at hg
            obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hxy; omega
          have hne1 : m₀ 0 1 - κ ≠ 0 := hnz_sub (by simpa using hmod.sub_right κ) h12
          have hne2 : m₀ 0 2 - κ ≠ 0 :=
            hnz_sub (by simpa using hmod.symm.sub_right κ) (Int.gcd_comm _ _ ▸ h12)
          let m₁ := NScheme.scheme3 (m₀ 0 1 - κ) (m₀ 0 2 - κ) (m₀ 1 2)
          let m₂ := NScheme.scheme3 κ κ 0
          have hm₁_nz : m₁.AllNonzero := by
            rw [NScheme.allNonzero_def]; intro i j hij
            fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
            · simpa [m₁] using hne1
            · simpa [m₁] using hne2
            · simpa [m₁] using NScheme.allNonzero_ne hnz₀ (by decide : (1 : Fin 3) ≠ 2)
          have hm₁_tri : HasTriangle m₁ := by
            rw [hasTriangle_def]; intro i j k hij hjk
            fin_cases i <;> fin_cases j <;> fin_cases k <;>
              first | exact absurd hij (by decide) | exact absurd hjk (by decide) |
                simpa [m₁] using ⟨h12.trans h13.symm, h13.trans h23.symm⟩
          have hm₁_cir : HasCircledast m₁ := by
            rw [hasCircledast_three_iff hm₁_nz]; intro h2
            have hg1 : g123 m₁ = 1 := by
              rw [g123_eq_of_le m₁ le_rfl]; simpa [m₁] using h12
            rw [hg1] at h2; omega
          refine ⟨m₁, m₂, (realizableOnTorus_three_iff hm₁_nz).mpr ⟨hm₁_tri, hm₁_cir⟩,
            realizableOnTorus_scheme3_a_a_zero κ, ?_⟩
          ext i j hij; fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
          · simp [m₁, m₂]
          · simp [m₁, m₂]
          · simp [m₁, m₂]
        have hnz : m.AllNonzero := by
          rw [NScheme.allNonzero_def]; intro i j hij
          fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
          · exact ha
          · exact hb
          · exact hc
        have hlift : ∀ σ : Equiv.Perm (Fin 3),
            (m.perm σ) 0 1 ≡ (m.perm σ) 0 2 [ZMOD 2] →
            ∃ m₁ m₂ : NScheme 3, RealizableOnTorus m₁ ∧ RealizableOnTorus m₂ ∧ m = m₁ + m₂ := by
          intro σ hmσ
          obtain ⟨m₁', m₂', hm1', hm2', heq'⟩ := hbase (m.perm σ) (hnz.perm σ) hmσ
          refine ⟨m₁'.perm σ⁻¹, m₂'.perm σ⁻¹, hm1'.perm σ⁻¹, hm2'.perm σ⁻¹, ?_⟩
          ext i j hij
          have he := congrFun (congrFun (congrArg DFunLike.coe heq') (σ⁻¹ i)) (σ⁻¹ j)
          simpa [NScheme.perm_apply, NScheme.add_apply] using he
        have hp_mod : a ≡ b [ZMOD 2] ∨ a ≡ c [ZMOD 2] ∨ b ≡ c [ZMOD 2] := by
          rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, Int.modEq_iff_dvd]; omega
        rcases hp_mod with h | h | h
        · exact hbase m hnz h
        · refine hlift (Equiv.swap 0 1) ?_
          have h01 : (m.perm (Equiv.swap 0 1)) 0 1 = -a := by
            rw [NScheme.perm_apply]; change m 1 0 = -m 0 1; exact m.skew 0 1
          have h02 : (m.perm (Equiv.swap 0 1)) 0 2 = c := by rw [NScheme.perm_apply]; rfl
          rw [h01, h02, Int.modEq_iff_dvd]
          rw [Int.modEq_iff_dvd] at h
          rcases h with ⟨k, hk⟩; exact ⟨k + a, by linarith⟩
        · refine hlift (Equiv.swap 0 2) ?_
          have h01 : (m.perm (Equiv.swap 0 2)) 0 1 = -c := by
            rw [NScheme.perm_apply]; change m 2 1 = -m 1 2; exact m.skew 1 2
          have h02 : (m.perm (Equiv.swap 0 2)) 0 2 = -b := by
            rw [NScheme.perm_apply]; change m 2 0 = -m 0 2; exact m.skew 0 2
          rw [h01, h02]; exact h.neg.symm

/-- `Theorem triples(a)` (`kesisen.tex:239-240`): every `3`-scheme is realizable on a genus-`2`
surface as the connected sum of two torus-realizable `3`-schemes. -/
theorem realizableOnGenus_two_three (m : NScheme 3) : RealizableOnGenus 2 m := by
  obtain ⟨m₁, m₂, hm₁, hm₂, rfl⟩ := exists_add_realizableOnTorus_three m
  exact realizableOnTorus_add hm₁ hm₂

/-- Every `3`-scheme has minimal genus `≤ 2`. -/
theorem minGenus_three_le_two (m : NScheme 3) : minGenus m ≤ 2 :=
  minGenus_le_of_realizableOnGenus (realizableOnGenus_two_three m)

/-- `Theorem triples(a)`: `supMinGenus 3 = 2` (`\ref{triples}`). -/
theorem supMinGenus_three : supMinGenus 3 = 2 := by
  refine le_antisymm (supMinGenus_le_sub_one (by decide)) ?_
  have h2 : minGenus (NScheme.scheme3 2 1 0) = 2 :=
    minGenus_scheme3_ab0_eq_two (by decide) (by decide) (by decide)
  have hbdd : BddAbove (Set.range (fun m : NScheme 3 ↦ minGenus m)) :=
    ⟨2, by rintro _ ⟨m, rfl⟩; exact minGenus_three_le_two m⟩
  rw [supMinGenus_def, ← h2]
  exact le_csSup hbdd ⟨NScheme.scheme3 2 1 0, rfl⟩

/-- `Theorem triples(a)`: no `3`-scheme is `2`-endemic (`\ref{triples}`). -/
theorem not_isGEndemic_two_three (m : NScheme 3) : ¬ IsGEndemic 2 m := by
  rw [isGEndemic_def]
  rintro ⟨_, _, hnot⟩
  obtain ⟨m₁, m₂, hm₁, hm₂, heq⟩ := exists_add_realizableOnTorus_three m
  rw [realizableOnTorus_def] at hm₁ hm₂
  exact hnot ⟨1, 1, le_rfl, le_rfl, rfl, m₁, m₂, hm₁, hm₂, heq⟩

end Papers.arxiv_2508_16323

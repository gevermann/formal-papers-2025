module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Yin Lee, Samy Tindel, "On the Fourier
   dimension of fractional Brownian graphs", arXiv:2510.09818, https://arxiv.org/abs/2510.09818v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09818.Defs

/-!
# Combinatorial Index Properties for Simplex Integration by Parts

This module proves the index separation, boundary non-differentiation, and tail-nonzero
properties (`arXiv:2510.09818v1`, `fourier-dim-4.tex`, Lemma `lem:p_i` and Steps 2(iii)–(iv)) for
the sign choice `σ : SigmaChoice q` and Rademacher sequence `ε ∈ rademacherSet (2 * q)`:

- `sigmaDiffIdx`, `sigmaDiffSet`, `sigmaDiffList`: coordinates in `Fin I` corresponding to
  differentiation variables `J3 σ`.
- `nonZeroPos_diff_sep` (`lem:p_i`): consecutive differentiation indices satisfy `p₁ + 1 < p₂`.
- `nonZeroPos_last_not_diff` / `nonZeroPos_last_notMem_sigmaDiffSet` (Step 2(iii)): `I - 1` is
  never a differentiation variable.
- `nonZeroPos_zero_not_diff_of_phiMinus`: `0 ∉ sigmaDiffSet σ ε` whenever `σ 0 = .phiMinus`.
- `jstarSet`, `nonZeroPos_Jstar_last`, `nonZeroPos_Jstar_adj` (Step 2(iv)): `I - 1 ∈ J^*` and
  consecutive coordinates cannot both miss `J^*`.
-/

public section

open Finset

namespace Papers.arxiv_2510_09818

section CombinatorialIndices

/-- For `ε ∈ rademacherSet (2 * q)` and `j ∈ J3 σ`, position `2 * j` belongs to
`nonZeroPositions (applySigmaSigns σ ε)`. -/
theorem mem_nonZeroPositions_of_mem_J3 {q : ℕ} (σ : SigmaChoice q) {ε : Fin (2 * q) → ℤ}
    (hε : ε ∈ rademacherSet (2 * q)) {j : Fin q} (hj : j ∈ J3 σ) :
    (⟨2 * j.1, by omega⟩ : Fin (2 * q)) ∈ nonZeroPositions (applySigmaSigns σ ε) :=
  mem_nonZeroPositions_iff.mpr ⟨ε ⟨2 * j.1, by omega⟩, by
    rw [applySigmaSigns_even, ite_eq_left_iff.mpr fun h ↦ absurd (mem_J3_iff.mp hj) h],
    rademacherSet_ne_zero hε _⟩

/-- Index `p : Fin (nonZeroPositions (applySigmaSigns σ ε)).card` corresponding to the
differentiation variable `u_{2j}` for `j ∈ J3 σ`. -/
def sigmaDiffIdx {q : ℕ} (σ : SigmaChoice q) {ε : Fin (2 * q) → ℤ}
    (hε : ε ∈ rademacherSet (2 * q)) (j : Fin q) (hj : j ∈ J3 σ) :
    Fin (nonZeroPositions (applySigmaSigns σ ε)).card :=
  ((nonZeroPositions (applySigmaSigns σ ε)).orderIsoOfFin rfl).symm
    ⟨⟨2 * j.1, by omega⟩, mem_nonZeroPositions_of_mem_J3 σ hε hj⟩

theorem sigmaDiffIdx_def {q : ℕ} (σ : SigmaChoice q) {ε : Fin (2 * q) → ℤ}
    (hε : ε ∈ rademacherSet (2 * q)) (j : Fin q) (hj : j ∈ J3 σ) :
    sigmaDiffIdx σ hε j hj =
      ((nonZeroPositions (applySigmaSigns σ ε)).orderIsoOfFin rfl).symm
        ⟨⟨2 * j.1, by omega⟩, mem_nonZeroPositions_of_mem_J3 σ hε hj⟩ := by rfl

@[simp]
theorem nonZeroEmb_sigmaDiffIdx {q : ℕ} (σ : SigmaChoice q) {ε : Fin (2 * q) → ℤ}
    (hε : ε ∈ rademacherSet (2 * q)) (j : Fin q) (hj : j ∈ J3 σ) :
    nonZeroEmb (applySigmaSigns σ ε) (sigmaDiffIdx σ hε j hj) = ⟨2 * j.1, by omega⟩ := by
  rw [nonZeroEmb_def, ← Finset.coe_orderIsoOfFin_apply, sigmaDiffIdx_def]
  exact congrArg Subtype.val (OrderIso.apply_symm_apply _ _)

theorem sigmaDiffIdx_lt_iff {q : ℕ} (σ : SigmaChoice q) {ε : Fin (2 * q) → ℤ}
    (hε : ε ∈ rademacherSet (2 * q)) {j₁ j₂ : Fin q} (hj₁ : j₁ ∈ J3 σ) (hj₂ : j₂ ∈ J3 σ) :
    sigmaDiffIdx σ hε j₁ hj₁ < sigmaDiffIdx σ hε j₂ hj₂ ↔ j₁ < j₂ := by
  rw [← (nonZeroEmb _).lt_iff_lt, nonZeroEmb_sigmaDiffIdx, nonZeroEmb_sigmaDiffIdx,
    Fin.lt_def, Fin.lt_def]
  dsimp only; omega

/-- Set of differentiation indices `p ∈ Fin I` corresponding to `J3 σ` inside
`nonZeroPositions (applySigmaSigns σ ε)`. -/
def sigmaDiffSet {q : ℕ} (σ : SigmaChoice q) (ε : Fin (2 * q) → ℤ) :
    Finset (Fin (nonZeroPositions (applySigmaSigns σ ε)).card) :=
  Finset.univ.filter fun p ↦ ∃ j ∈ J3 σ, (nonZeroEmb (applySigmaSigns σ ε) p).1 = 2 * j.1

theorem sigmaDiffSet_def {q : ℕ} (σ : SigmaChoice q) (ε : Fin (2 * q) → ℤ) :
    sigmaDiffSet σ ε = Finset.univ.filter
      fun p ↦ ∃ j ∈ J3 σ, (nonZeroEmb (applySigmaSigns σ ε) p).1 = 2 * j.1 := by rfl

@[grind =]
theorem mem_sigmaDiffSet_iff {q : ℕ} {σ : SigmaChoice q} {ε : Fin (2 * q) → ℤ}
    {p : Fin (nonZeroPositions (applySigmaSigns σ ε)).card} :
    p ∈ sigmaDiffSet σ ε ↔ ∃ j ∈ J3 σ, (nonZeroEmb (applySigmaSigns σ ε) p).1 = 2 * j.1 := by
  simp [sigmaDiffSet_def]

theorem sigmaDiffIdx_mem_sigmaDiffSet {q : ℕ} (σ : SigmaChoice q) {ε : Fin (2 * q) → ℤ}
    (hε : ε ∈ rademacherSet (2 * q)) {j : Fin q} (hj : j ∈ J3 σ) :
    sigmaDiffIdx σ hε j hj ∈ sigmaDiffSet σ ε :=
  mem_sigmaDiffSet_iff.mpr ⟨j, hj, by rw [nonZeroEmb_sigmaDiffIdx]⟩

theorem sigmaDiffSet_eq_image {q : ℕ} (σ : SigmaChoice q) {ε : Fin (2 * q) → ℤ}
    (hε : ε ∈ rademacherSet (2 * q)) :
    sigmaDiffSet σ ε = (J3 σ).attach.image fun j ↦ sigmaDiffIdx σ hε j.1 j.2 := by
  ext p; simp only [mem_sigmaDiffSet_iff, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists]
  exact ⟨fun ⟨j, hj, hp⟩ ↦ ⟨j, hj, (nonZeroEmb _).injective
      (by rw [nonZeroEmb_sigmaDiffIdx]; exact Fin.ext hp.symm)⟩,
    fun ⟨j, hj, heq⟩ ↦ ⟨j, hj, heq ▸ nonZeroEmb_sigmaDiffIdx σ hε j hj ▸ rfl⟩⟩

theorem card_sigmaDiffSet {q : ℕ} (σ : SigmaChoice q) {ε : Fin (2 * q) → ℤ}
    (hε : ε ∈ rademacherSet (2 * q)) : (sigmaDiffSet σ ε).card = (J3 σ).card := by
  rw [sigmaDiffSet_eq_image σ hε, Finset.card_image_of_injective, Finset.card_attach]
  rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ heq
  have h := congrArg (nonZeroEmb (applySigmaSigns σ ε)) heq
  rw [nonZeroEmb_sigmaDiffIdx, nonZeroEmb_sigmaDiffIdx] at h
  exact Subtype.ext (Fin.ext (by simpa [Fin.ext_iff] using h))

/-- Canonical ascending list of differentiation indices in `Fin I`. -/
def sigmaDiffList {q : ℕ} (σ : SigmaChoice q) (ε : Fin (2 * q) → ℤ) :
    List (Fin (nonZeroPositions (applySigmaSigns σ ε)).card) := (sigmaDiffSet σ ε).sort (· ≤ ·)

theorem sigmaDiffList_def {q : ℕ} (σ : SigmaChoice q) (ε : Fin (2 * q) → ℤ) :
    sigmaDiffList σ ε = (sigmaDiffSet σ ε).sort (· ≤ ·) := by rfl

theorem sigmaDiffList_nodup {q : ℕ} (σ : SigmaChoice q) (ε : Fin (2 * q) → ℤ) :
    (sigmaDiffList σ ε).Nodup := by
  rw [sigmaDiffList_def]; exact Finset.sort_nodup (sigmaDiffSet σ ε) (· ≤ ·)

@[simp]
theorem sigmaDiffList_toFinset {q : ℕ} (σ : SigmaChoice q) (ε : Fin (2 * q) → ℤ) :
    (sigmaDiffList σ ε).toFinset = sigmaDiffSet σ ε := by
  rw [sigmaDiffList_def]; exact Finset.sort_toFinset (sigmaDiffSet σ ε) _

private lemma sum_Ico_applySigmaSigns {q : ℕ} (σ : SigmaChoice q) (ε : Fin (2 * q) → ℤ) (a : ℕ)
    (ha : ∀ haq : a < q, σ ⟨a, haq⟩ ≠ .phiPlus) :
    ∀ k : ℕ, a + k ≤ q →
      ∑ r ∈ Finset.Ico (2 * a + 1) (2 * (a + k)),
          (if hr : r < 2 * q then (applySigmaSigns σ ε ⟨r, hr⟩).getD 0 else 0) =
        (∑ r ∈ Finset.Ico (2 * a + 1) (2 * (a + k)), if hr : r < 2 * q then ε ⟨r, hr⟩ else 0) +
          if 0 < k then if hak : a + k < q then
            if σ ⟨a + k, hak⟩ = .phiMinus then ε ⟨2 * (a + k), by omega⟩ else 0 else 0 else 0
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := sum_Ico_applySigmaSigns σ ε a ha k (by omega)
    have hbq : a + k < q := by omega
    have hsplit : ∀ f : ℕ → ℤ, ∑ r ∈ Finset.Ico (2 * a + 1) (2 * (a + (k + 1))), f r =
        (∑ r ∈ Finset.Ico (2 * a + 1) (2 * (a + k)), f r) +
          (if 0 < k then f (2 * (a + k)) else 0) + f (2 * (a + k) + 1) := fun f ↦ by
      rw [show 2 * (a + (k + 1)) = 2 * (a + k) + 1 + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
      rcases k with _ | k
      · simp
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_lt_succ k) h),
          Finset.sum_Ico_succ_top (by omega)]
    rw [hsplit, hsplit, ih]
    have hodd : (applySigmaSigns σ ε ⟨2 * (a + k) + 1, by omega⟩).getD 0 =
        ε ⟨2 * (a + k) + 1, by omega⟩ +
        (if σ ⟨a + k, hbq⟩ = .phiPlus then ε ⟨2 * (a + k), by omega⟩ else 0) +
        (if hb1 : a + k + 1 < q then
          if σ ⟨a + k + 1, hb1⟩ = .phiMinus then ε ⟨2 * (a + k + 1), by omega⟩ else 0 else 0) := by
      have hid0 : ∀ hb1 : a + k + 1 < q,
          (⟨2 * (a + k) + 2, by omega⟩ : Fin (2 * q)) = ⟨2 * (a + k + 1), by omega⟩ :=
        fun _ ↦ Fin.ext (by dsimp; omega)
      rw [applySigmaSigns_odd σ ε ⟨a + k, hbq⟩]; simp only [Option.getD_some]
      by_cases hb1 : a + k + 1 < q <;> simp only [hb1, ↓reduceDIte, hid0]
    have hid1 : ∀ hk1 : a + (k + 1) < q,
        (⟨a + (k + 1), hk1⟩ : Fin q) = ⟨a + k + 1, by omega⟩ := fun _ ↦ Fin.ext rfl
    simp only [show 2 * (a + k) + 1 < 2 * q by omega, show 2 * (a + k) < 2 * q by omega,
      ↓reduceDIte, hodd, Nat.zero_lt_succ, ↓reduceIte,
      show (a + (k + 1) < q) ↔ (a + k + 1 < q) by omega, hid1]
    rcases k with _ | k
    · simp only [lt_self_iff_false, ↓reduceIte, add_zero, zero_add, ha hbq]; ring
    · simp only [Nat.zero_lt_succ, ↓reduceIte, applySigmaSigns_even σ ε ⟨a + (k + 1), hbq⟩]
      cases hσ : σ ⟨a + (k + 1), hbq⟩ <;> simp only [hσ, ↓reduceIte, Option.getD_some,
        Option.getD_none, show SigmaOp.phiMinus ≠ .deriv by decide,
        show SigmaOp.phiMinus ≠ .phiPlus by decide, show SigmaOp.phiPlus ≠ .deriv by decide,
        show SigmaOp.phiPlus ≠ .phiMinus by decide, show SigmaOp.deriv ≠ .phiPlus by decide,
        show SigmaOp.deriv ≠ .phiMinus by decide, hbq, ↓reduceDIte] <;> ring

private lemma exists_nonZeroEmb_Ico {q : ℕ} (σ : SigmaChoice q) {ε : Fin (2 * q) → ℤ}
    (hε : ε ∈ rademacherSet (2 * q)) {a b : ℕ} (hab : a < b) (hbq : b ≤ q)
    (ha : σ ⟨a, by omega⟩ ≠ .phiPlus) (hb : ∀ hbq' : b < q, σ ⟨b, hbq'⟩ ≠ .phiMinus) :
    ∃ p : Fin (nonZeroPositions (applySigmaSigns σ ε)).card,
      2 * a + 1 ≤ (nonZeroEmb (applySigmaSigns σ ε) p).1 ∧
      (nonZeroEmb (applySigmaSigns σ ε) p).1 < 2 * b := by
  have hsum_eq := sum_Ico_applySigmaSigns σ ε a (fun _ ↦ ha) (b - a) (by omega)
  have hba : a + (b - a) = b := by omega
  simp only [hba, show 0 < b - a by omega, ↓reduceIte,
    show (if hak : b < q then if σ ⟨b, hak⟩ = .phiMinus then ε ⟨2 * b, by omega⟩ else 0 else 0) =
      0 by by_cases hbq' : b < q <;> simp [hbq', hb], add_zero] at hsum_eq
  have hne : ∑ r ∈ Finset.Ico (2 * a + 1) (2 * b),
      (if hr : r < 2 * q then ε ⟨r, hr⟩ else 0) ≠ 0 := fun hz ↦ by
    have hmod := congrArg (· % 2) hz; rw [Finset.sum_int_mod] at hmod
    have hones : ∀ r ∈ Finset.Ico (2 * a + 1) (2 * b),
        (if hr : r < 2 * q then ε ⟨r, hr⟩ else 0) % 2 = 1 := fun r hr ↦ by
      have hrq : r < 2 * q := by rw [Finset.mem_Ico] at hr; omega
      simp only [hrq, ↓reduceDIte]
      rcases (mem_rademacherSet_iff.mp hε) ⟨r, hrq⟩ with h | h <;> simp [h]
    rw [Finset.sum_congr rfl hones, Finset.sum_const, nsmul_eq_mul, mul_one,
      Nat.card_Ico, Int.zero_emod] at hmod; omega
  obtain ⟨r, hr, hrnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum_eq ▸ hne)
  have hrq : r < 2 * q := by rw [Finset.mem_Ico] at hr; omega
  simp only [hrq, ↓reduceDIte] at hrnz
  have hmem : (⟨r, hrq⟩ : Fin (2 * q)) ∈ nonZeroPositions (applySigmaSigns σ ε) := by
    rw [mem_nonZeroPositions_iff]; cases hval : applySigmaSigns σ ε ⟨r, hrq⟩ with
    | none => simp [hval] at hrnz | some z => exact ⟨z, rfl, by simpa [hval] using hrnz⟩
  obtain ⟨p, hp⟩ : (⟨r, hrq⟩ : Fin (2 * q)) ∈ Set.range (nonZeroEmb (applySigmaSigns σ ε)) := by
    rw [nonZeroEmb_def, Finset.range_orderEmbOfFin]; exact hmem
  exact ⟨p, by rw [hp]; exact (Finset.mem_Ico.mp hr).1, by rw [hp]; exact (Finset.mem_Ico.mp hr).2⟩

/-- **Lemma (`lem:p_i`)**: any two distinct differentiation indices `p₁ < p₂` in `sigmaDiffSet σ ε`
satisfy `p₁.1 + 1 < p₂.1`. -/
theorem nonZeroPos_diff_sep {q : ℕ} {σ : SigmaChoice q} {ε : Fin (2 * q) → ℤ}
    (hε : ε ∈ rademacherSet (2 * q))
    {p₁ p₂ : Fin (nonZeroPositions (applySigmaSigns σ ε)).card}
    (hp₁ : p₁ ∈ sigmaDiffSet σ ε) (hp₂ : p₂ ∈ sigmaDiffSet σ ε) (h12 : p₁ < p₂) :
    p₁.1 + 1 < p₂.1 := by
  obtain ⟨j₁, hj₁, h1⟩ := mem_sigmaDiffSet_iff.mp hp₁
  obtain ⟨j₂, hj₂, h2⟩ := mem_sigmaDiffSet_iff.mp hp₂
  have hj12 : j₁.1 < j₂.1 := by
    have hlt := (nonZeroEmb (applySigmaSigns σ ε)).strictMono h12
    rw [Fin.lt_def, h1, h2] at hlt; omega
  obtain ⟨p, hp1, hp2⟩ := exists_nonZeroEmb_Ico σ hε hj12 j₂.2.le
    (by rw [mem_J3_iff.mp hj₁]; decide) (fun _ ↦ by rw [mem_J3_iff.mp hj₂]; decide)
  have h1p : p₁ < p := by rw [← (nonZeroEmb _).lt_iff_lt, Fin.lt_def, h1]; omega
  have hp2' : p < p₂ := by rw [← (nonZeroEmb _).lt_iff_lt, Fin.lt_def, h2]; omega
  omega

/-- **Step 2(iii)**: if `0 < q` and `(J3 σ).Nonempty`, then `0 < I` and every differentiation index
`p ∈ sigmaDiffSet σ ε` satisfies `p.1 + 1 < I` (so `I - 1` is never a differentiation index). -/
theorem nonZeroPos_last_not_diff {q : ℕ} {σ : SigmaChoice q} {ε : Fin (2 * q) → ℤ}
    (hε : ε ∈ rademacherSet (2 * q)) (_hq : 0 < q) (hJ3 : (J3 σ).Nonempty) :
    0 < (nonZeroPositions (applySigmaSigns σ ε)).card ∧
      ∀ p ∈ sigmaDiffSet σ ε, p.1 + 1 < (nonZeroPositions (applySigmaSigns σ ε)).card := by
  obtain ⟨j₀, hj₀⟩ := hJ3
  refine ⟨Finset.card_pos.mpr ⟨_, mem_nonZeroPositions_of_mem_J3 σ hε hj₀⟩, fun p hp ↦ ?_⟩
  obtain ⟨j, hj, hpj⟩ := mem_sigmaDiffSet_iff.mp hp
  obtain ⟨p', hp', _⟩ := exists_nonZeroEmb_Ico σ hε j.2 le_rfl
    (by rw [mem_J3_iff.mp hj]; decide) (fun hq' ↦ absurd hq' (lt_irrefl q))
  have hpp' : p < p' := by rw [← (nonZeroEmb _).lt_iff_lt, Fin.lt_def, hpj]; omega
  have hp'_lt := p'.isLt; omega

/-- Corollary of Step 2(iii): when `0 < I`, `I - 1` is never in `sigmaDiffSet σ ε`. -/
theorem nonZeroPos_last_notMem_sigmaDiffSet {q : ℕ} {σ : SigmaChoice q} {ε : Fin (2 * q) → ℤ}
    (hε : ε ∈ rademacherSet (2 * q))
    (hI : 0 < (nonZeroPositions (applySigmaSigns σ ε)).card) :
    (⟨(nonZeroPositions (applySigmaSigns σ ε)).card - 1, by omega⟩ :
      Fin (nonZeroPositions (applySigmaSigns σ ε)).card) ∉ sigmaDiffSet σ ε := fun hp ↦ by
  obtain ⟨j, hj, _⟩ := mem_sigmaDiffSet_iff.mp hp
  have hlt := (nonZeroPos_last_not_diff hε (Fin.pos j) ⟨j, hj⟩).2 _ hp
  dsimp only at hlt; omega

/-- When `0 < q`, `σ ⟨0, _⟩ = .phiMinus`, and `(J3 σ).Nonempty`, index `0` is never a
differentiation index in `sigmaDiffSet σ ε`. -/
theorem nonZeroPos_zero_not_diff_of_phiMinus {q : ℕ} {σ : SigmaChoice q} {ε : Fin (2 * q) → ℤ}
    (hε : ε ∈ rademacherSet (2 * q)) (hq : 0 < q) (hσ0 : σ ⟨0, hq⟩ = .phiMinus)
    (hJ3 : (J3 σ).Nonempty) :
    0 < (nonZeroPositions (applySigmaSigns σ ε)).card ∧
      ∀ hI : 0 < (nonZeroPositions (applySigmaSigns σ ε)).card,
        (⟨0, hI⟩ : Fin (nonZeroPositions (applySigmaSigns σ ε)).card) ∉ sigmaDiffSet σ ε := by
  obtain ⟨j₀, hj₀⟩ := hJ3
  refine ⟨Finset.card_pos.mpr ⟨_, mem_nonZeroPositions_of_mem_J3 σ hε hj₀⟩, fun hI hp ↦ ?_⟩
  obtain ⟨k₀, hk₀, h0k⟩ := mem_sigmaDiffSet_iff.mp hp
  have hk₀_pos : 0 < k₀.1 := by
    by_contra hk0
    have h1 := mem_J3_iff.mp
      ((Fin.ext (Nat.eq_zero_of_not_pos hk0) : k₀ = (⟨0, hq⟩ : Fin q)) ▸ hk₀)
    rw [hσ0] at h1; cases h1
  obtain ⟨p', _, hp'2⟩ := exists_nonZeroEmb_Ico σ hε hk₀_pos k₀.2.le
    (by rw [hσ0]; decide) (fun _ ↦ by rw [mem_J3_iff.mp hk₀]; decide)
  have hp'lt : p' < ⟨0, hI⟩ := by rw [← (nonZeroEmb _).lt_iff_lt, Fin.lt_def, h0k]; exact hp'2
  exact Nat.not_lt_zero p'.1 hp'lt

/-- Tail-nonzero index set `J^*` for coefficient vector `a : Fin I → ℝ`. -/
noncomputable def jstarSet {I : ℕ} (a : Fin I → ℝ) : Finset (Fin I) :=
  Finset.univ.filter fun i : Fin I ↦ ∑ j ∈ Finset.Ici i, a j ≠ 0

theorem jstarSet_def {I : ℕ} (a : Fin I → ℝ) :
    jstarSet a = Finset.univ.filter fun i : Fin I ↦ ∑ j ∈ Finset.Ici i, a j ≠ 0 := by rfl

@[simp, grind =]
theorem mem_jstarSet_iff {I : ℕ} {a : Fin I → ℝ} {i : Fin I} :
    i ∈ jstarSet a ↔ ∑ j ∈ Finset.Ici i, a j ≠ 0 := by simp [jstarSet_def]

/-- **Step 2(iv), part 1**: for `a i = (nonZeroCoeffs α i : ℝ)` with `0 < I`,
`I - 1 ∈ jstarSet a`. -/
theorem nonZeroPos_Jstar_last {n : ℕ} (α : Fin n → Option ℤ)
    (hI : 0 < (nonZeroPositions α).card) :
    (⟨(nonZeroPositions α).card - 1, by omega⟩ : Fin (nonZeroPositions α).card) ∈
      jstarSet (fun i ↦ (nonZeroCoeffs α i : ℝ)) := by
  let last : Fin (nonZeroPositions α).card := ⟨(nonZeroPositions α).card - 1, by omega⟩
  have hIci : Finset.Ici last = {last} := by
    ext j; simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.ext_iff, Fin.le_def, last]; omega
  rw [mem_jstarSet_iff, hIci, Finset.sum_singleton]; exact_mod_cast nonZeroCoeffs_ne_zero α last

/-- **Step 2(iv), part 2**: for `a i = (nonZeroCoeffs α i : ℝ)` and `i + 1 < I`, at least one of
`i` or `i + 1` belongs to `jstarSet a`. -/
theorem nonZeroPos_Jstar_adj {n : ℕ} (α : Fin n → Option ℤ)
    {i : Fin (nonZeroPositions α).card} (hi : i.1 + 1 < (nonZeroPositions α).card) :
    i ∈ jstarSet (fun k ↦ (nonZeroCoeffs α k : ℝ)) ∨
      (⟨i.1 + 1, hi⟩ : Fin (nonZeroPositions α).card) ∈
        jstarSet (fun k ↦ (nonZeroCoeffs α k : ℝ)) := by
  by_contra h; push Not at h
  let i1 : Fin (nonZeroPositions α).card := ⟨i.1 + 1, hi⟩
  have h1 : ∑ j ∈ Finset.Ici i, (nonZeroCoeffs α j : ℝ) = 0 := by simpa using h.1
  have h2 : ∑ j ∈ Finset.Ici i1, (nonZeroCoeffs α j : ℝ) = 0 := by simpa using h.2
  have hIci : Finset.Ici i = insert i (Finset.Ici i1) := by
    ext j; simp only [Finset.mem_Ici, Finset.mem_insert, Fin.ext_iff, Fin.le_def, i1]; omega
  rw [hIci, Finset.sum_insert (by simp [Finset.mem_Ici, Fin.le_def, i1]), h2, add_zero] at h1
  exact nonZeroCoeffs_ne_zero α i (by exact_mod_cast h1)

end CombinatorialIndices

end Papers.arxiv_2510_09818

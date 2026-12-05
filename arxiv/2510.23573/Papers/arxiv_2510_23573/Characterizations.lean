module

/- Source paper attribution (adapted work):
Kyle Celano, Abigail Ollson, Niraj Velankar, and Jun Yan,
"An Erdős–Szekeres type result for words with repeats", arXiv:2510.23573,
https://arxiv.org/abs/2510.23573 (Discrete Mathematics & Theoretical Computer Science,
vol. 28:1, Permutation Patterns 2025, DOI: 10.46298/dmtcs.16801, 2026).
Copyright © 2026 Kyle Celano, Abigail Ollson, Niraj Velankar, and Jun Yan.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
(CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
source paper; no endorsement by the original authors or licensor is implied.
See README.md. -/

public import Papers.arxiv_2510_23573.Patterns

/-!
# Structural Pattern Containment Characterizations (`arXiv:2510.23573`)

Order-embedding and subword characterizations for the unavoidable repeat pattern families of Celano,
Ollson, Velankar, and Yan, *An Erdős–Szekeres type result for words with repeats*
(`arXiv:2510.23573`):

1. **Block-repeat patterns**: `containsPattern_blockRepeatPattern_orient_iff` characterizes
   containment of `orient (blockRepeatPattern k m) e` via `m + 1` monotone/antitone values
   occurring in `k + 1`-element separated position blocks.
2. **Double monotone patterns**: `containsPattern_doublePattern_iff` and
   `containsPattern_doublePattern_of_adj` characterize containment of `doublePattern n e` via
   `n + 1` separated occurrence pairs `p₀ a < p₁ a` with `p₁ a < p₀ b` for `a < b`.
3. **Bimonotone patterns**: `containsPattern_biMonotonePattern_iff`,
   `isWordOrderIso_append_biMonotonePattern`, `containsPattern_biMonotonePattern_of_sublist`, and
   `containsPattern_biMonotonePattern_of_image_eq` characterize and construct occurrences of
   `biMonotonePattern m e₁ e₂`.
4. **Negative benchmarks**: `not_containsPattern_doublePattern_one_id` and
   `not_containsPattern_biMonotonePattern_one_id`.

## Main declarations

- `Papers.arxiv_2510_23573.containsPattern_blockRepeatPattern_orient_iff`
- `Papers.arxiv_2510_23573.containsPattern_doublePattern_iff`
- `Papers.arxiv_2510_23573.containsPattern_doublePattern_of_adj`
- `Papers.arxiv_2510_23573.containsPattern_biMonotonePattern_iff`
- `Papers.arxiv_2510_23573.isWordOrderIso_append_biMonotonePattern`
- `Papers.arxiv_2510_23573.containsPattern_biMonotonePattern_of_sublist`
- `Papers.arxiv_2510_23573.containsPattern_biMonotonePattern_of_image_eq`
- `Papers.arxiv_2510_23573.not_containsPattern_doublePattern_one_id`
- `Papers.arxiv_2510_23573.not_containsPattern_biMonotonePattern_one_id`

## Source correspondence

- `final.tex` (lines 164–183, 198–217, 391–460, 475–493):
  structural characterizations of the patterns in Theorem `\label{prop: word with m repeats}`,
  Proposition `\label{prop: bound is tight}`, Lemma `\label{claim: p and r concat containment}`,
  and Theorem `\label{thm:asym}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_23573

open List

section Characterizations

variable {α : Type*} [LinearOrder α]

private def blockIndex (k m : ℕ) (a : Fin (m + 1)) (r : Fin (k + 1)) :
    Fin ((m + 1) * (k + 1)) :=
  ⟨a.val * (k + 1) + r.val, by
    have h1 : a.val * (k + 1) + r.val < a.val * (k + 1) + (k + 1) := Nat.add_lt_add_left r.isLt _
    have h2 : a.val * (k + 1) + (k + 1) = (a.val + 1) * (k + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    have h3 : (a.val + 1) * (k + 1) ≤ (m + 1) * (k + 1) := Nat.mul_le_mul_right _ a.isLt
    omega⟩

private lemma blockIndex_lt_iff (k m : ℕ) (a₁ a₂ : Fin (m + 1)) (r₁ r₂ : Fin (k + 1)) :
    blockIndex k m a₁ r₁ < blockIndex k m a₂ r₂ ↔ a₁ < a₂ ∨ (a₁ = a₂ ∧ r₁ < r₂) := by
  simp only [blockIndex, Fin.lt_def, Fin.ext_iff]
  constructor
  · intro h
    rcases lt_trichotomy a₁.val a₂.val with hlt | heq | hgt
    · exact Or.inl hlt
    · right; refine ⟨heq, ?_⟩; rw [heq] at h; omega
    · have hmul : (a₂.val + 1) * (k + 1) ≤ a₁.val * (k + 1) := Nat.mul_le_mul_right _ hgt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      have hr₂ : r₂.val < k + 1 := r₂.isLt
      omega
  · rintro (hlt | ⟨heq, hr⟩)
    · have hmul : (a₁.val + 1) * (k + 1) ≤ a₂.val * (k + 1) := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      have hr₁ : r₁.val < k + 1 := r₁.isLt
      omega
    · rw [heq]; omega

private lemma get_orient_blockRepeatPattern (k m : ℕ) (e : WordDir)
    (a : Fin (m + 1)) (r : Fin (k + 1)) :
    (orient (blockRepeatPattern k m) e).get ((blockIndex k m a r).cast (by simp)) =
      (e.applyFin a).val := by
  have hdiv : (a.val * (k + 1) + r.val) / (k + 1) = a.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.succ_pos k),
      Nat.div_eq_of_lt r.isLt, Nat.zero_add]
  cases e with
  | id =>
    simp only [get_eq_getElem, orient_id, getElem_blockRepeatPattern]
    exact hdiv
  | rev =>
    simp only [get_eq_getElem, orient_rev, getElem_blockRepeatPattern_reverse, Fin.val_cast,
      blockIndex, WordDir.applyFin_rev, Fin.val_rev]
    rw [hdiv]
    omega

private lemma wordDir_lt_iff {a₁ a₂ : ℕ} (e : WordDir) {m : ℕ}
    (ha₁ : a₁ < m + 1) (ha₂ : a₂ < m + 1) :
    ((e.applyFin ⟨a₁, ha₁⟩).val < (e.applyFin ⟨a₂, ha₂⟩).val) ↔
      match e with | .id => a₁ < a₂ | .rev => a₂ < a₁ := by
  cases e with
  | id => rfl
  | rev => simp only [WordDir.applyFin_rev, Fin.val_rev]; omega

/-- Structural characterization of `w.ContainsPattern (orient (blockRepeatPattern k m) e)`:
existence of `m + 1` strictly monotone (`.id`) or strictly antitone (`.rev`) values `v` whose
`k + 1` occurrences appear in non-overlapping, strictly ordered blocks `p a`. -/
theorem containsPattern_blockRepeatPattern_orient_iff
    {w : List α} {k m : ℕ} {e : WordDir} :
    w.ContainsPattern (orient (blockRepeatPattern k m) e) ↔
      ∃ (v : Fin (m + 1) → α) (p : Fin (m + 1) → Fin (k + 1) → Fin w.length),
        (∀ a : Fin (m + 1), StrictMono (p a)) ∧
        (∀ a b : Fin (m + 1), a < b → ∀ r₁ r₂ : Fin (k + 1), p a r₁ < p b r₂) ∧
        (∀ a : Fin (m + 1), ∀ r : Fin (k + 1), w.get (p a r) = v a) ∧
        (match e with | .id => StrictMono v | .rev => StrictAnti v) := by
  have hlen : (orient (blockRepeatPattern k m) e).length = (m + 1) * (k + 1) := by simp
  constructor
  · rintro ⟨f, hf⟩
    let p : Fin (m + 1) → Fin (k + 1) → Fin w.length :=
      fun a r ↦ f ((blockIndex k m a r).cast hlen.symm)
    let v : Fin (m + 1) → α := fun a ↦ w.get (p a 0)
    refine ⟨v, p, ?_, ?_, ?_, ?_⟩
    · intro a r₁ r₂ hr
      exact f.strictMono ((blockIndex_lt_iff k m a a r₁ r₂).mpr (Or.inr ⟨rfl, hr⟩))
    · intro a b hab r₁ r₂
      exact f.strictMono ((blockIndex_lt_iff k m a b r₁ r₂).mpr (Or.inl hab))
    · intro a r
      have heq_pat : (orient (blockRepeatPattern k m) e).get
          ((blockIndex k m a r).cast hlen.symm) =
          (orient (blockRepeatPattern k m) e).get
            ((blockIndex k m a 0).cast hlen.symm) := by
        rw [get_orient_blockRepeatPattern, get_orient_blockRepeatPattern]
      rcases lt_trichotomy (w.get (p a r)) (v a) with hlt | heq | hgt
      · have := (hf _ _).mp hlt; rw [heq_pat] at this; exact absurd this (lt_irrefl _)
      · exact heq
      · have := (hf _ _).mp hgt; rw [heq_pat] at this; exact absurd this (lt_irrefl _)
    · cases e with
      | id =>
        intro a b hab
        refine (hf ((blockIndex k m a 0).cast hlen.symm)
          ((blockIndex k m b 0).cast hlen.symm)).mpr ?_
        rw [get_orient_blockRepeatPattern, get_orient_blockRepeatPattern]; exact hab
      | rev =>
        intro a b hab
        refine (hf ((blockIndex k m b 0).cast hlen.symm)
          ((blockIndex k m a 0).cast hlen.symm)).mpr ?_
        rw [get_orient_blockRepeatPattern, get_orient_blockRepeatPattern]
        simp only [WordDir.applyFin_rev, Fin.val_rev]
        have : a.val < b.val := hab; have : b.val < m + 1 := b.isLt; omega
  · rintro ⟨v, p, hp_mono, hp_sep, hp_val, hv⟩
    let idxA : Fin (orient (blockRepeatPattern k m) e).length → Fin (m + 1) := fun i ↦
      ⟨i.val / (k + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mpr (hlen ▸ i.isLt)⟩
    let idxR : Fin (orient (blockRepeatPattern k m) e).length → Fin (k + 1) := fun i ↦
      ⟨i.val % (k + 1), Nat.mod_lt i.val (Nat.succ_pos k)⟩
    have hid : ∀ i : Fin (orient (blockRepeatPattern k m) e).length,
        ((blockIndex k m (idxA i) (idxR i)).cast hlen.symm) = i := fun i ↦ by
      ext; simp only [Fin.val_cast, blockIndex, idxA, idxR]; rw [Nat.mul_comm, Nat.div_add_mod]
    let g : Fin (orient (blockRepeatPattern k m) e).length → Fin w.length :=
      fun i ↦ p (idxA i) (idxR i)
    have hg : StrictMono g := by
      intro i j hij
      have hbi : blockIndex k m (idxA i) (idxR i) < blockIndex k m (idxA j) (idxR j) := by
        rw [Fin.lt_def] at hij ⊢
        simp only [blockIndex, idxA, idxR]
        rw [Nat.mul_comm (i.val / (k + 1)), Nat.div_add_mod,
          Nat.mul_comm (j.val / (k + 1)), Nat.div_add_mod]
        exact hij
      rcases (blockIndex_lt_iff k m _ _ _ _).mp hbi with hlt | ⟨heq, hlt⟩
      · exact hp_sep _ _ hlt _ _
      · dsimp only [g]; rw [heq]; exact hp_mono _ hlt
    refine ⟨OrderEmbedding.ofStrictMono g hg, fun i j ↦ ?_⟩
    change w.get (p (idxA i) (idxR i)) < w.get (p (idxA j) (idxR j)) ↔ _
    rw [hp_val, hp_val]
    have hpat : ∀ t : Fin (orient (blockRepeatPattern k m) e).length,
        (orient (blockRepeatPattern k m) e).get t =
          (e.applyFin (idxA t)).val := fun t ↦ by
      simpa [hid t] using get_orient_blockRepeatPattern k m e (idxA t) (idxR t)
    rw [hpat i, hpat j, wordDir_lt_iff e (idxA i).isLt (idxA j).isLt]
    cases e with
    | id => exact hv.lt_iff_lt
    | rev => exact hv.lt_iff_gt

/-- Structural characterization of `w.ContainsPattern (doublePattern n e)`:
existence of `n + 1` strictly monotone (`.id`) or strictly antitone (`.rev`) values `v` with
pairs of positions `p₀ a < p₁ a` appearing in non-overlapping order `p₁ a < p₀ b` for `a < b`. -/
theorem containsPattern_doublePattern_iff {w : List α} {n : ℕ} {e : WordDir} :
    w.ContainsPattern (doublePattern n e) ↔
      ∃ (v : Fin (n + 1) → α) (p₀ p₁ : Fin (n + 1) → Fin w.length),
        (∀ a : Fin (n + 1), p₀ a < p₁ a) ∧
        (∀ a b : Fin (n + 1), a < b → p₁ a < p₀ b) ∧
        (∀ a : Fin (n + 1), w.get (p₀ a) = v a ∧ w.get (p₁ a) = v a) ∧
        (match e with | .id => StrictMono v | .rev => StrictAnti v) := by
  rw [doublePattern_def, containsPattern_blockRepeatPattern_orient_iff]
  constructor
  · rintro ⟨v, p, hp_mono, hp_sep, hp_val, hv⟩
    refine ⟨v, fun a ↦ p a 0, fun a ↦ p a 1, ?_, ?_, ?_, hv⟩
    · intro a; exact hp_mono a (by decide)
    · intro a b hab; exact hp_sep a b hab 1 0
    · intro a; exact ⟨hp_val a 0, hp_val a 1⟩
  · rintro ⟨v, p₀, p₁, h01, hsep, hval, hv⟩
    let p : Fin (n + 1) → Fin 2 → Fin w.length := fun a r ↦ if r = 0 then p₀ a else p₁ a
    refine ⟨v, p, ?_, ?_, ?_, hv⟩
    · intro a r₁ r₂ hr
      fin_cases r₁ <;> fin_cases r₂
      · exact absurd hr (lt_irrefl _)
      · simpa [p] using h01 a
      · exact absurd hr (by decide)
      · exact absurd hr (lt_irrefl _)
    · intro a b hab r₁ r₂
      have h0a := h01 a; have h0b := h01 b; have h10 := hsep a b hab
      fin_cases r₁ <;> fin_cases r₂ <;> simp [p] <;> omega
    · intro a r
      fin_cases r <;> [exact (hval a).1; exact (hval a).2]

/-- Adjacent-block constructor for `w.ContainsPattern (doublePattern n e)` requiring only
`p₁ a.castSucc < p₀ a.succ` between consecutive blocks. -/
theorem containsPattern_doublePattern_of_adj {w : List α} {n : ℕ} {e : WordDir}
    (v : Fin (n + 1) → α) (p₀ p₁ : Fin (n + 1) → Fin w.length)
    (h01 : ∀ a : Fin (n + 1), p₀ a < p₁ a)
    (hadj : ∀ a : Fin n, p₁ a.castSucc < p₀ a.succ)
    (hval : ∀ a : Fin (n + 1), w.get (p₀ a) = v a ∧ w.get (p₁ a) = v a)
    (hv : match e with | .id => StrictMono v | .rev => StrictAnti v) :
    w.ContainsPattern (doublePattern n e) := by
  refine containsPattern_doublePattern_iff.mpr ⟨v, p₀, p₁, h01, ?_, hval, hv⟩
  intro a b hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
  have hd' : b.val = a.val + 1 + d := by simpa using hd
  clear hd
  induction d generalizing a with
  | zero =>
    have ha : a.val < n := by omega
    have h1 : (⟨a.val, ha⟩ : Fin n).castSucc = a := Fin.ext rfl
    have h2 : (⟨a.val, ha⟩ : Fin n).succ = b := by simp only [Fin.ext_iff, Fin.val_succ]; omega
    simpa [h1, h2] using hadj ⟨a.val, ha⟩
  | succ d ih =>
    have ha' : a.val + 1 < n + 1 := by omega
    have ha_n : a.val < n := by omega
    have h1 : (⟨a.val, ha_n⟩ : Fin n).castSucc = a := Fin.ext rfl
    have h2 : (⟨a.val, ha_n⟩ : Fin n).succ = (⟨a.val + 1, ha'⟩ : Fin (n + 1)) := rfl
    have hstep : p₁ a < p₀ ⟨a.val + 1, ha'⟩ := by simpa [h1, h2] using hadj ⟨a.val, ha_n⟩
    have htail : p₁ ⟨a.val + 1, ha'⟩ < p₀ b :=
      ih ⟨a.val + 1, ha'⟩ (by change a.val + 1 < b.val; omega)
        (by change b.val = (a.val + 1) + 1 + d; omega)
    exact lt_trans hstep (lt_trans (h01 ⟨a.val + 1, ha'⟩) htail)

private lemma getElem_biMonotonePattern_left (m : ℕ) (e₁ e₂ : WordDir) {i : ℕ}
    (hi : i < m + 1) (hi_len : i < (biMonotonePattern m e₁ e₂).length) :
    (biMonotonePattern m e₁ e₂)[i]'hi_len = (e₁.applyFin ⟨i, hi⟩).val := by
  have h' : i < (orient (incWord m) e₁).length := by simpa using hi
  have happ : (biMonotonePattern m e₁ e₂)[i]'hi_len = (orient (incWord m) e₁)[i]'h' := by
    simpa [biMonotonePattern_def] using List.getElem_append_left h'
  rw [happ, getElem_incWord_orient]

private lemma getElem_biMonotonePattern_right (m : ℕ) (e₁ e₂ : WordDir) {i : ℕ}
    (hlo : m + 1 ≤ i) (hi_len : i < (biMonotonePattern m e₁ e₂).length) :
    (biMonotonePattern m e₁ e₂)[i]'hi_len =
      (e₂.applyFin (⟨i - (m + 1), by
        have := length_biMonotonePattern m e₁ e₂; omega⟩ : Fin (m + 1))).val := by
  have hge : (orient (incWord m) e₁).length ≤ i := by simpa using hlo
  have hlen_bi := length_biMonotonePattern m e₁ e₂
  have hlen1 : (orient (incWord m) e₁).length = m + 1 := by simp
  have hlen2 : (orient (incWord m) e₂).length = m + 1 := by simp
  have hi2 : i - (orient (incWord m) e₁).length < (orient (incWord m) e₂).length := by omega
  have happ : (biMonotonePattern m e₁ e₂)[i]'hi_len =
      (orient (incWord m) e₂)[i - (orient (incWord m) e₁).length]'hi2 := by
    simpa [biMonotonePattern_def] using List.getElem_append_right hge
  rw [happ, getElem_incWord_orient]
  congr 2; ext; simp

/-- Structural characterization of `w.ContainsPattern (biMonotonePattern m e₁ e₂)`:
existence of `m + 1` strictly increasing values `u` appearing in order `e₁` at strictly increasing
indices `p₁` followed by the same values in order `e₂` at strictly increasing indices `p₂` with
`∀ a b, p₁ a < p₂ b`. -/
theorem containsPattern_biMonotonePattern_iff {w : List α} {m : ℕ} {e₁ e₂ : WordDir} :
    w.ContainsPattern (biMonotonePattern m e₁ e₂) ↔
      ∃ (u : Fin (m + 1) → α) (p₁ p₂ : Fin (m + 1) ↪o Fin w.length),
        StrictMono u ∧
        (∀ a b : Fin (m + 1), p₁ a < p₂ b) ∧
        (∀ a : Fin (m + 1), w.get (p₁ a) = u (e₁.applyFin a)) ∧
        (∀ b : Fin (m + 1), w.get (p₂ b) = u (e₂.applyFin b)) := by
  have hlen : (biMonotonePattern m e₁ e₂).length = 2 * m + 2 := length_biMonotonePattern m e₁ e₂
  constructor
  · rintro ⟨f, hf⟩
    let idx₁ : Fin (m + 1) ↪o Fin (biMonotonePattern m e₁ e₂).length :=
      OrderEmbedding.ofStrictMono (fun a ↦ ⟨a.val, by rw [hlen]; omega⟩) (fun _ _ hab ↦ hab)
    let idx₂ : Fin (m + 1) ↪o Fin (biMonotonePattern m e₁ e₂).length :=
      OrderEmbedding.ofStrictMono (fun b ↦ ⟨m + 1 + b.val, by rw [hlen]; omega⟩)
        (fun a b hab ↦ by change m + 1 + a.val < m + 1 + b.val; exact Nat.add_lt_add_left hab _)
    let p₁ : Fin (m + 1) ↪o Fin w.length := idx₁.trans f
    let p₂ : Fin (m + 1) ↪o Fin w.length := idx₂.trans f
    let u : Fin (m + 1) → α := fun k ↦ w.get (p₁ (e₁.applyFin k))
    have hget₁ : ∀ a : Fin (m + 1),
        (biMonotonePattern m e₁ e₂).get (idx₁ a) = (e₁.applyFin a).val := fun a ↦ by
      rw [get_eq_getElem]; exact getElem_biMonotonePattern_left m e₁ e₂ a.isLt (idx₁ a).isLt
    have hget₂ : ∀ b : Fin (m + 1),
        (biMonotonePattern m e₁ e₂).get (idx₂ b) = (e₂.applyFin b).val := fun b ↦ by
      rw [get_eq_getElem]
      have h2 := getElem_biMonotonePattern_right m e₁ e₂
        (i := (idx₂ b).val) (by change m + 1 ≤ m + 1 + b.val; omega) (idx₂ b).isLt
      rw [h2]; congr 2; ext; change m + 1 + b.val - (m + 1) = b.val; omega
    refine ⟨u, p₁, p₂, ?_, ?_, ?_, ?_⟩
    · intro k₁ k₂ hk
      refine (hf (idx₁ (e₁.applyFin k₁)) (idx₁ (e₁.applyFin k₂))).mpr ?_
      rw [hget₁, hget₁, WordDir.applyFin_applyFin, WordDir.applyFin_applyFin]; exact hk
    · intro a b; exact f.strictMono (show idx₁ a < idx₂ b by change a.val < m + 1 + b.val; omega)
    · intro a; dsimp only [u]; rw [WordDir.applyFin_applyFin]
    · intro b
      dsimp only [u]
      have heq : (biMonotonePattern m e₁ e₂).get (idx₂ b) =
          (biMonotonePattern m e₁ e₂).get (idx₁ (e₁.applyFin (e₂.applyFin b))) := by
        rw [hget₂, hget₁, WordDir.applyFin_applyFin]
      rcases lt_trichotomy (w.get (p₂ b)) (w.get (p₁ (e₁.applyFin (e₂.applyFin b)))) with
          hlt | heq' | hgt
      · have := (hf (idx₂ b) (idx₁ (e₁.applyFin (e₂.applyFin b)))).mp hlt
        rw [heq] at this; exact absurd this (lt_irrefl _)
      · exact heq'
      · have := (hf (idx₁ (e₁.applyFin (e₂.applyFin b))) (idx₂ b)).mp hgt
        rw [heq] at this; exact absurd this (lt_irrefl _)
  · rintro ⟨u, p₁, p₂, hu, hsep, hp₁, hp₂⟩
    let g : Fin (biMonotonePattern m e₁ e₂).length → Fin w.length := fun i ↦
      if h : i.val < m + 1 then p₁ ⟨i.val, h⟩
      else p₂ ⟨i.val - (m + 1), by have := i.isLt; omega⟩
    have hg : StrictMono g := by
      intro i j hij
      dsimp only [g]
      split_ifs with hi hj hj
      · exact p₁.strictMono hij
      · exact hsep _ _
      · exact absurd (lt_trans (show i.val < j.val from hij) hj) hi
      · exact p₂.strictMono (by
          change i.val - (m + 1) < j.val - (m + 1)
          have : m + 1 ≤ i.val := Nat.not_lt.mp hi; have : i.val < j.val := hij; omega)
    refine ⟨OrderEmbedding.ofStrictMono g hg, fun i j ↦ ?_⟩
    have hval : ∀ t : Fin (biMonotonePattern m e₁ e₂).length,
        ∃ k : Fin (m + 1),
          w.get (g t) = u k ∧ (biMonotonePattern m e₁ e₂).get t = k.val := fun t ↦ by
      by_cases h : t.val < m + 1
      · have hg_eq : g t = p₁ ⟨t.val, h⟩ := by dsimp only [g]; split_ifs; rfl
        refine ⟨e₁.applyFin ⟨t.val, h⟩, ?_, ?_⟩
        · rw [hg_eq, hp₁]
        · rw [get_eq_getElem]; exact getElem_biMonotonePattern_left m e₁ e₂ h t.isLt
      · have hge : m + 1 ≤ t.val := Nat.le_of_not_lt h
        have hlt : t.val - (m + 1) < m + 1 := by have := t.isLt; omega
        have hg_eq : g t = p₂ ⟨t.val - (m + 1), hlt⟩ := by dsimp only [g]; split_ifs; rfl
        refine ⟨e₂.applyFin ⟨t.val - (m + 1), hlt⟩, ?_, ?_⟩
        · rw [hg_eq, hp₂]
        · rw [get_eq_getElem]; exact getElem_biMonotonePattern_right m e₁ e₂ hge t.isLt
    obtain ⟨ki, hwi, hpi⟩ := hval i
    obtain ⟨kj, hwj, hpj⟩ := hval j
    change w.get (g i) < w.get (g j) ↔
      (biMonotonePattern m e₁ e₂).get i < (biMonotonePattern m e₁ e₂).get j
    rw [hwi, hwj, hpi, hpj, hu.lt_iff_lt]
    rfl

omit [LinearOrder α] in
private lemma get_orient_applyFin (w : List α) {m : ℕ} (hlen : w.length = m + 1)
    (e : WordDir) (a : Fin (m + 1)) :
    w.get (a.cast hlen.symm) = (orient w e).get ((e.applyFin a).cast (by simp [hlen])) := by
  cases e with
  | id =>
    simp only [get_eq_getElem, orient_id, Fin.val_cast, WordDir.applyFin_id]
  | rev =>
    simp only [get_eq_getElem, orient_rev, List.getElem_reverse, Fin.val_cast, WordDir.applyFin_rev,
      Fin.val_rev]
    congr 1
    omega

/-- Two strictly monotone subwords `u₁, u₂` of length `m + 1` with matching letter sets concatenate
to a word order-isomorphic to `biMonotonePattern m e₁ e₂`. -/
theorem isWordOrderIso_append_biMonotonePattern {u₁ u₂ : List α} {m : ℕ} {e₁ e₂ : WordDir}
    (hlen₁ : u₁.length = m + 1) (hlen₂ : u₂.length = m + 1) (hfin : u₁.toFinset = u₂.toFinset)
    (h₁ : match e₁ with | .id => IsStrictlyIncreasing u₁ | .rev => IsStrictlyDecreasing u₁)
    (h₂ : match e₂ with | .id => IsStrictlyIncreasing u₂ | .rev => IsStrictlyDecreasing u₂) :
    IsWordOrderIso (u₁ ++ u₂) (biMonotonePattern m e₁ e₂) := by
  have hinc₁ : IsStrictlyIncreasing (orient u₁ e₁) := by
    cases e₁ <;>
      [simpa only [orient_id] using h₁;
       simpa only [orient_rev, isStrictlyIncreasing_reverse_iff] using h₁]
  have hinc₂ : IsStrictlyIncreasing (orient u₂ e₂) := by
    cases e₂ <;>
      [simpa only [orient_id] using h₂;
       simpa only [orient_rev, isStrictlyIncreasing_reverse_iff] using h₂]
  have hperm : (orient u₁ e₁).Perm (orient u₂ e₂) := by
    refine (List.perm_ext_iff_of_nodup (nodup_of_isStrictlyIncreasing hinc₁)
      (nodup_of_isStrictlyIncreasing hinc₂)).mpr fun x ↦ ?_
    rw [← mem_toFinset, ← mem_toFinset, toFinset_orient, toFinset_orient, hfin]
  have heq : orient u₁ e₁ = orient u₂ e₂ :=
    hperm.eq_of_pairwise (fun a _ b _ hab hba ↦ absurd (hab.trans hba) (lt_irrefl _))
      ((isStrictlyIncreasing_def _).mp hinc₁) ((isStrictlyIncreasing_def _).mp hinc₂)
  let u : Fin (m + 1) → α := fun k ↦
    (orient u₁ e₁).get (k.cast (by rw [length_orient, hlen₁]))
  have hu : StrictMono u := fun a b hab ↦ isStrictlyIncreasing_iff_get.mp hinc₁ _ _ hab
  have hget₁ : ∀ a : Fin (m + 1), u₁.get (a.cast hlen₁.symm) = u (e₁.applyFin a) :=
    get_orient_applyFin u₁ hlen₁ e₁
  have hget₂ : ∀ b : Fin (m + 1), u₂.get (b.cast hlen₂.symm) = u (e₂.applyFin b) := fun b ↦ by
    rw [get_orient_applyFin u₂ hlen₂ e₂ b]
    change (orient u₂ e₂)[(e₂.applyFin b).val]'(by rw [length_orient, hlen₂]; exact Fin.isLt _) =
      (orient u₁ e₁)[(e₂.applyFin b).val]'(by rw [length_orient, hlen₁]; exact Fin.isLt _)
    simp only [heq]
  have hlen : (u₁ ++ u₂).length = (biMonotonePattern m e₁ e₂).length := by
    rw [length_append, hlen₁, hlen₂, length_biMonotonePattern]; omega
  refine IsWordOrderIso.of_length_eq hlen fun i j ↦ ?_
  have hlen_app : (u₁ ++ u₂).length = 2 * m + 2 := by rw [length_append, hlen₁, hlen₂]; omega
  have hval : ∀ t : Fin (u₁ ++ u₂).length,
      ∃ k : Fin (m + 1),
        (u₁ ++ u₂).get t = u k ∧
        (biMonotonePattern m e₁ e₂).get (t.cast hlen) = k.val := fun t ↦ by
    have ht_lt : t.val < 2 * m + 2 := hlen_app ▸ t.isLt
    by_cases h : t.val < m + 1
    · refine ⟨e₁.applyFin ⟨t.val, h⟩, ?_, ?_⟩
      · have ht₁ : t.val < u₁.length := by omega
        have hget_app : (u₁ ++ u₂).get t = u₁.get ⟨t.val, ht₁⟩ := by
          simp [get_eq_getElem, List.getElem_append_left ht₁]
        rw [hget_app]; simpa using hget₁ ⟨t.val, h⟩
      · rw [get_eq_getElem]; exact getElem_biMonotonePattern_left m e₁ e₂ h (t.cast hlen).isLt
    · have hge : u₁.length ≤ t.val := by omega
      have hlt : t.val - (m + 1) < m + 1 := by omega
      refine ⟨e₂.applyFin ⟨t.val - (m + 1), hlt⟩, ?_, ?_⟩
      · have hget_app : (u₁ ++ u₂).get t = u₂.get ⟨t.val - u₁.length, by omega⟩ := by
          simp [get_eq_getElem, List.getElem_append_right hge]
        rw [hget_app]
        have hb := hget₂ ⟨t.val - (m + 1), hlt⟩
        convert hb using 2; ext; simp [hlen₁]
      · rw [get_eq_getElem]
        exact getElem_biMonotonePattern_right m e₁ e₂
          (show m + 1 ≤ (t.cast hlen).val by simpa using Nat.le_of_not_lt h) (t.cast hlen).isLt
  obtain ⟨ki, hwi, hpi⟩ := hval i
  obtain ⟨kj, hwj, hpj⟩ := hval j
  rw [hwi, hwj, hpi, hpj, hu.lt_iff_lt]
  rfl

/-- Sufficient condition for containing `biMonotonePattern m e₁ e₂` from a concatenated subword
`u₁ ++ u₂ <+ w` of two strictly monotone subwords of length `m + 1` with matching letter sets. -/
theorem containsPattern_biMonotonePattern_of_sublist {w u₁ u₂ : List α} {m : ℕ}
    {e₁ e₂ : WordDir} (hsub : u₁ ++ u₂ <+ w) (hlen₁ : u₁.length = m + 1)
    (hlen₂ : u₂.length = m + 1) (hfin : u₁.toFinset = u₂.toFinset)
    (h₁ : match e₁ with | .id => IsStrictlyIncreasing u₁ | .rev => IsStrictlyDecreasing u₁)
    (h₂ : match e₂ with | .id => IsStrictlyIncreasing u₂ | .rev => IsStrictlyDecreasing u₂) :
    w.ContainsPattern (biMonotonePattern m e₁ e₂) :=
  containsPattern_iff_exists_sublist_isWordOrderIso.mpr
    ⟨u₁ ++ u₂, hsub, isWordOrderIso_append_biMonotonePattern hlen₁ hlen₂ hfin h₁ h₂⟩

/-- Order-embedding sufficient condition for containing `biMonotonePattern m e₁ e₂`: if `p₁, p₂`
are separated strictly monotone/antitone embeddings of length `m + 1` with identical value sets,
then `w` contains `biMonotonePattern m e₁ e₂`. -/
theorem containsPattern_biMonotonePattern_of_image_eq {w : List α} {m : ℕ} {e₁ e₂ : WordDir}
    (p₁ p₂ : Fin (m + 1) ↪o Fin w.length) (hsep : ∀ a b : Fin (m + 1), p₁ a < p₂ b)
    (h₁ : match e₁ with
      | .id => StrictMono (fun a ↦ w.get (p₁ a))
      | .rev => StrictAnti (fun a ↦ w.get (p₁ a)))
    (h₂ : match e₂ with
      | .id => StrictMono (fun b ↦ w.get (p₂ b))
      | .rev => StrictAnti (fun b ↦ w.get (p₂ b)))
    (him : Finset.univ.image (fun a ↦ w.get (p₁ a)) =
      Finset.univ.image (fun b ↦ w.get (p₂ b))) :
    w.ContainsPattern (biMonotonePattern m e₁ e₂) := by
  let f₁ : Fin (m + 1) → α := fun k ↦ w.get (p₁ (e₁.applyFin k))
  let f₂ : Fin (m + 1) → α := fun k ↦ w.get (p₂ (e₂.applyFin k))
  have hf₁ : StrictMono f₁ := by
    cases e₁ with
    | id => exact h₁
    | rev => exact fun _ _ h ↦ h₁ (Fin.rev_lt_rev.mpr h)
  have hf₂ : StrictMono f₂ := by
    cases e₂ with
    | id => exact h₂
    | rev => exact fun _ _ h ↦ h₂ (Fin.rev_lt_rev.mpr h)
  let S : Finset α := Finset.univ.image f₁
  have hS₁ : S = Finset.univ.image (fun a ↦ w.get (p₁ a)) := by
    ext x; simp only [S, Finset.mem_image, Finset.mem_univ, true_and, f₁]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨e₁.applyFin k, hk⟩,
      fun ⟨a, ha⟩ ↦ ⟨e₁.applyFin a, by simpa using ha⟩⟩
  have hS₂ : Finset.univ.image f₂ = Finset.univ.image (fun b ↦ w.get (p₂ b)) := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, f₂]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨e₂.applyFin k, hk⟩,
      fun ⟨b, hb⟩ ↦ ⟨e₂.applyFin b, by simpa using hb⟩⟩
  have hcard : S.card = m + 1 := by
    rw [Finset.card_image_of_injective _ hf₁.injective, Finset.card_fin]
  have hemb₁ : OrderEmbedding.ofStrictMono f₁ hf₁ = S.orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique' hcard fun k ↦ Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  have hemb₂ : OrderEmbedding.ofStrictMono f₂ hf₂ = S.orderEmbOfFin hcard := by
    refine Finset.orderEmbOfFin_unique' hcard fun k ↦ ?_
    rw [hS₁, him, ← hS₂]
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  have heq_f : f₁ = f₂ := funext fun k ↦
    congrArg (fun g : Fin (m + 1) ↪o α ↦ g k) (hemb₁.trans hemb₂.symm)
  refine containsPattern_biMonotonePattern_iff.mpr ⟨f₁, p₁, p₂, hf₁, hsep, ?_, ?_⟩
  · intro a; simp only [f₁, WordDir.applyFin_applyFin]
  · intro b; rw [heq_f]; simp only [f₂, WordDir.applyFin_applyFin]

section NegativeBenchmarks

/-- Negative benchmark: `0101` avoids `0011` (`doublePattern 1 .id`). -/
theorem not_containsPattern_doublePattern_one_id :
    ¬ ([0, 1, 0, 1] : List ℕ).ContainsPattern (doublePattern 1 .id) := by
  rw [containsPattern_doublePattern_iff]
  rintro ⟨v, p₀, p₁, h01, hsep, hval, hv⟩
  have h00 : (p₀ 0).val < (p₁ 0).val := h01 0
  have h01' : (p₀ 1).val < (p₁ 1).val := h01 1
  have hsep' : (p₁ 0).val < (p₀ 1).val := hsep 0 1 (by decide)
  have hvlt : v 0 < v 1 := hv (by decide)
  obtain ⟨hv00, hv01⟩ := hval 0
  obtain ⟨hv10, hv11⟩ := hval 1
  revert hv00 hv01 hv10 hv11 h00 h01' hsep'
  generalize p₀ 0 = x0; generalize p₁ 0 = x1; generalize p₀ 1 = y0; generalize p₁ 1 = y1
  fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;> simp
  omega

/-- Negative benchmark: `0011` avoids `0101` (`biMonotonePattern 1 .id .id`). -/
theorem not_containsPattern_biMonotonePattern_one_id :
    ¬ ([0, 0, 1, 1] : List ℕ).ContainsPattern (biMonotonePattern 1 .id .id) := by
  rw [containsPattern_biMonotonePattern_iff]
  rintro ⟨u, p₁, p₂, hu, hsep, hp₁, hp₂⟩
  have h1 : (p₁ 0).val < (p₁ 1).val := p₁.strictMono (show (0 : Fin 2) < 1 by decide)
  have h2 : (p₂ 0).val < (p₂ 1).val := p₂.strictMono (show (0 : Fin 2) < 1 by decide)
  have h12 : (p₁ 1).val < (p₂ 0).val := hsep 1 0
  have hult : u 0 < u 1 := hu (by decide)
  have a0 := hp₁ 0; have a1 := hp₁ 1; have b0 := hp₂ 0; have b1 := hp₂ 1
  revert a0 a1 b0 b1 h1 h2 h12
  generalize p₁ 0 = x0; generalize p₁ 1 = x1; generalize p₂ 0 = y0; generalize p₂ 1 = y1
  fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;> simp
  omega

end NegativeBenchmarks

end Characterizations

end Papers.arxiv_2510_23573

end

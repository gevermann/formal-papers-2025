module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietrich Kuske, "The theory of reachability
   in trace-pushdown systems", arXiv:2507.15733, https://arxiv.org/abs/2507.15733, DOI:
   https://doi.org/10.46298/fi.16091. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15733.FinNFA
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

/-!
# Tuple-Encoded `FinNFA` Builders for FNF-Automatic Relations

This module provides base-`M` tuple encodings and concrete computable `FinNFA` builders for
fnf-automatic relations (`efnfNFA`, `efnfTupleNFA`, `filterSymbols`, `eqTrackNFA`, `idRelNFA`,
`complRelNFA`, `liftRelNFA`, `invRelNFA`, `projLastNFA`, `compRelNFA`, `constWordPadNFA`, and
`onePairNFA`), together with their primitive-recursiveness proofs.
-/

public section

namespace Papers.arxiv_2507_15733

namespace FinNFA

/-- Base-`M` encoding of a `k`-tuple `v : Fin k → Fin M` into `ℕ`. -/
def tupleEnc {M : ℕ} : ∀ {k : ℕ}, (Fin k → Fin M) → ℕ
  | 0, _ => 0
  | _ + 1, v => (v 0).val + M * tupleEnc (fun i => v i.succ)

/-- Extract the `i`-th base-`M` digit of `c`. -/
def coordOf (M i c : ℕ) : ℕ :=
  (c / M ^ i) % M

theorem coordOf_lt {M : ℕ} (hM : 0 < M) (i c : ℕ) : coordOf M i c < M :=
  Nat.mod_lt _ hM

/-- Reindex a base-`M` tuple code `c` according to coordinate index list `idxs`. -/
def reindexCode (M : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | i :: rest, c => coordOf M i c + M * reindexCode M rest c

/-- Code of the constant `k`-tuple `(sym, ..., sym)` in base `M`. -/
def constTupleCode (M : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, sym => sym + M * constTupleCode M k sym

theorem tupleEnc_lt {M k : ℕ} (v : Fin k → Fin M) : tupleEnc v < M ^ k := by
  induction k with
  | zero => simp [tupleEnc]
  | succ k ih =>
    simp only [tupleEnc, pow_succ']
    have h0 : (v 0).val < M := (v 0).isLt
    have hrest : tupleEnc (fun i => v i.succ) < M ^ k := ih _
    calc (v 0).val + M * tupleEnc (fun i => v i.succ)
        < M + M * tupleEnc (fun i => v i.succ) := Nat.add_lt_add_right h0 _
      _ = M * (tupleEnc (fun i => v i.succ) + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ M * M ^ k := Nat.mul_le_mul_left M hrest

theorem coordOf_tupleEnc {M k : ℕ} (v : Fin k → Fin M) (i : Fin k) :
    coordOf M i.val (tupleEnc v) = (v i).val := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    have hM : 0 < M := Nat.pos_of_ne_zero (by
      intro h0; have := (v 0).isLt; omega)
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, coordOf, pow_zero, Nat.div_one, tupleEnc]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (v 0).isLt]
    · intro j
      simp only [Fin.val_succ, coordOf, tupleEnc, pow_succ']
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hM,
        Nat.div_eq_of_lt (v 0).isLt, Nat.zero_add]
      exact ih (fun r => v r.succ) j

theorem tupleEnc_inj {M k : ℕ} : Function.Injective (tupleEnc (M := M) (k := k)) := by
  intro v w h
  funext i
  apply Fin.ext
  rw [← coordOf_tupleEnc v i, ← coordOf_tupleEnc w i, h]

theorem tupleEnc_surj {M k : ℕ} (hM : 0 < M) {c : ℕ} (hc : c < M ^ k) :
    ∃ v : Fin k → Fin M, tupleEnc v = c := by
  induction k generalizing c with
  | zero =>
    simp only [pow_zero] at hc
    exact ⟨Fin.elim0, by simp [tupleEnc]; omega⟩
  | succ k ih =>
    have hdiv : c / M < M ^ k := by
      rw [pow_succ'] at hc
      exact Nat.div_lt_of_lt_mul hc
    obtain ⟨v', hv'⟩ := ih hdiv
    refine ⟨Fin.cons ⟨c % M, Nat.mod_lt c hM⟩ v', ?_⟩
    simp only [tupleEnc, Fin.cons_zero, Fin.cons_succ, hv']
    have := Nat.mod_add_div c M
    omega

theorem reindexCode_tupleEnc {M k j : ℕ} (v : Fin k → Fin M) (f : Fin j → Fin k) :
    reindexCode M (List.ofFn (fun i : Fin j => (f i).val)) (tupleEnc v) =
      tupleEnc (fun i : Fin j => v (f i)) := by
  induction j with
  | zero => simp [reindexCode, tupleEnc]
  | succ j ih =>
    simp only [List.ofFn_succ, reindexCode, tupleEnc, coordOf_tupleEnc]
    congr 2
    exact ih (fun i => f i.succ)

theorem constTupleCode_eq_tupleEnc {M k : ℕ} (sym : Fin M) :
    constTupleCode M k sym.val = tupleEnc (fun _ : Fin k => sym) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [constTupleCode, tupleEnc, ih]

@[simp]
theorem tupleEnc_zero {M : ℕ} (v : Fin 0 → Fin M) : tupleEnc v = 0 := by rfl

theorem tupleEnc_succ {M k : ℕ} (v : Fin (k + 1) → Fin M) :
    tupleEnc v = (v 0).val + M * tupleEnc (fun i => v i.succ) := by rfl

theorem tupleEnc_fin1 {M : ℕ} (v : Fin 1 → Fin M) : tupleEnc v = (v 0).val := by
  simp [tupleEnc]

theorem tupleEnc_fin2 {M : ℕ} (v : Fin 2 → Fin M) :
    tupleEnc v = (v 0).val + M * (v 1).val := by
  simp [tupleEnc]

end FinNFA

namespace FinNFA

/-- 1-track `eFNF` NFA over `M` independent sets given step predicate `efnfStep a b`
(`B ⊆ D(A)`). State `M` is the start state; state `a < M` remembers the previous symbol `a`. -/
def efnfNFA (M : ℕ) (efnfStep : ℕ → ℕ → Bool) : FinNFA :=
  let firstTrans := (List.range M).map (fun b => (M, b, b))
  let stepTrans := (List.range M).flatMap (fun a =>
    ((List.range M).filter (fun b => efnfStep a b)).map (fun b => (a, b, b)))
  ⟨M + 1, [M], firstTrans ++ stepTrans, List.range (M + 1)⟩

/-- `k`-track `eFNF` NFA accepting `L_{univ}` on `(𝔉^k)*`. -/
def efnfTupleNFA (M : ℕ) (efnfStep : ℕ → ℕ → Bool) (k : ℕ) : FinNFA :=
  (List.range k).foldr
    (fun i acc => ((efnfNFA M efnfStep).preimageAlpha (M ^ k) (coordOf M i)).inter acc)
    (allBelow (M ^ k))

/-- Single-state filter NFA accepting words whose symbols `c < M ^ k` satisfy `p c = true`. -/
def filterSymbols (N : ℕ) (p : ℕ → Bool) : FinNFA :=
  ⟨1, [0], ((List.range N).filter p).map (fun c => (0, c, 0)), [0]⟩

/-- Equality NFA on `k`-tuples enforcing track `i` equals track `j`. -/
def eqTrackNFA (M : ℕ) (efnfStep : ℕ → ℕ → Bool) (k i j : ℕ) : FinNFA :=
  (efnfTupleNFA M efnfStep k).inter
    (filterSymbols (M ^ k) (fun c => decide (coordOf M i c = coordOf M j c)))

/-- Identity NFA `L_{Id_𝕄}` on `2`-tuples. -/
def idRelNFA (M : ℕ) (efnfStep : ℕ → ℕ → Bool) : FinNFA :=
  eqTrackNFA M efnfStep 2 0 1

/-- Complement of a `k`-ary fnf-automatic relation NFA. -/
def complRelNFA (M : ℕ) (efnfStep : ℕ → ℕ → Bool) (k : ℕ) (A : FinNFA) : FinNFA :=
  (A.compl (M ^ k)).inter (efnfTupleNFA M efnfStep k)

/-- Reindex / lift a `j`-ary relation NFA into a `k`-ary relation NFA along coordinate list
`idxs` (length `j`, entries `< k`), intersected with `efnfTupleNFA k`. -/
def liftRelNFA (M : ℕ) (efnfStep : ℕ → ℕ → Bool) (k : ℕ) (idxs : List ℕ) (A : FinNFA) : FinNFA :=
  (A.preimageAlpha (M ^ k) (reindexCode M idxs)).inter (efnfTupleNFA M efnfStep k)

/-- Inversion NFA `L_{ℜ⁻¹}` reversing the `k` coordinates of `A`. -/
def invRelNFA (M : ℕ) (k : ℕ) (A : FinNFA) : FinNFA :=
  A.preimageAlpha (M ^ k) (reindexCode M (List.range k).reverse)

/-- Existential projection of a `(k + 1)`-ary relation NFA onto its first `k` coordinates
(dropping coordinate `k`, stripping trailing `(∅, ..., ∅)*`). -/
def projLastNFA (M k emptyIdx : ℕ) (A : FinNFA) : FinNFA :=
  ((A.inter (allBelow (M ^ (k + 1)))).mapAlpha (fun c => c % M ^ k)).rightQuotientSym
    (constTupleCode M k emptyIdx)

/-- Binary relational composition NFA `L_{ℜ₁ ∘ ℜ₂}` (`main.tex` lines 970–1007). -/
def compRelNFA (M emptyIdx : ℕ) (A₁ A₂ : FinNFA) : FinNFA :=
  let L₁ := A₁.preimageAlpha (M ^ 3) (reindexCode M [0, 1])
  let L₂ := A₂.preimageAlpha (M ^ 3) (reindexCode M [1, 2])
  let L := (L₁.inter L₂).mapAlpha (reindexCode M [0, 2])
  L.rightQuotientSym (emptyIdx + M * emptyIdx)

/-- Constant-trace NFA for `{[u]}` on 1 track: `word w` padded with trailing `emptyIdx*`. -/
def constWordPadNFA (emptyIdx : ℕ) (w : List ℕ) : FinNFA :=
  (word w).concat (filterSymbols (emptyIdx + 1) (fun c => decide (c = emptyIdx)))

/-- Constant-pair NFA for `{(1, 1)}` on 2 tracks: `{(∅, ∅)}*`. -/
def onePairNFA (M emptyIdx : ℕ) : FinNFA :=
  filterSymbols (M ^ 2) (fun c => decide (c = emptyIdx + M * emptyIdx))

theorem mem_accepts_filterSymbols (N : ℕ) (p : ℕ → Bool) (w : List ℕ) :
    w ∈ (filterSymbols N p).accepts ↔ ∀ c ∈ w, c < N ∧ p c = true := by
  have hreach : ∀ u : List ℕ, (filterSymbols N p).Reach 0 u 0 ↔ ∀ c ∈ u, c < N ∧ p c = true := by
    intro u
    induction u with
    | nil => simp [filterSymbols]
    | cons a us ih =>
      simp only [reach_cons, step_iff, filterSymbols, List.mem_map, List.mem_filter, List.mem_range,
        List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨r, ⟨_, _, b, ⟨hb, hpb⟩, heq⟩, hru⟩
        have hba : b = a := (Prod.mk.inj (Prod.mk.inj heq).2).1
        have hr0 : r = 0 := (Prod.mk.inj (Prod.mk.inj heq).2).2.symm
        subst hba; subst hr0
        exact ⟨⟨hb, hpb⟩, ih.mp hru⟩
      · rintro ⟨⟨ha, hpa⟩, hus⟩
        exact ⟨0, ⟨by omega, by omega, a, ⟨ha, hpa⟩, rfl⟩, ih.mpr hus⟩
  rw [mem_accepts]
  constructor
  · rintro ⟨p₀, hp₀, q₀, hq₀, hr⟩
    simp only [filterSymbols, List.mem_singleton] at hp₀ hq₀
    subst hp₀; subst hq₀
    exact (hreach w).mp hr
  · intro hw
    exact ⟨0, by simp [filterSymbols], 0, by simp [filterSymbols], (hreach w).mpr hw⟩

theorem mem_accepts_efnfNFA (M : ℕ) (efnfStep : ℕ → ℕ → Bool) (w : List ℕ) :
    w ∈ (efnfNFA M efnfStep).accepts ↔
      (∀ a ∈ w, a < M) ∧
      ∀ (i : ℕ) (hi : i + 1 < w.length), efnfStep (w[i]'(by omega)) (w[i + 1]'hi) = true := by
  have hreach_prev : ∀ (prev : ℕ) (hprev : prev < M) (u : List ℕ) (q : ℕ),
      (efnfNFA M efnfStep).Reach prev u q ↔
        (∀ a ∈ u, a < M) ∧
        (∀ hne : u ≠ [], efnfStep prev (u[0]'(List.length_pos_of_ne_nil hne)) = true) ∧
        (∀ (i : ℕ) (hi : i + 1 < u.length), efnfStep (u[i]'(by omega)) (u[i + 1]'hi) = true) ∧
        q = u.getLastD prev := by
    intro prev hprev u
    induction u generalizing prev with
    | nil =>
      intro q
      simp only [reach_nil, efnfNFA, List.not_mem_nil, false_implies, implies_true, ne_eq,
        not_true_eq_false, List.length_nil, Nat.not_lt_zero, List.getLastD_nil, true_and]
      exact ⟨fun h => ⟨fun hf => hf.elim, fun _ hf => hf.elim, h.2.symm⟩,
        fun ⟨_, _, hq⟩ => ⟨by omega, hq.symm⟩⟩
    | cons a us ih =>
      intro q
      simp only [reach_cons, step_iff, efnfNFA, List.mem_append, List.mem_map, List.mem_flatMap,
        List.mem_filter, List.mem_range, List.mem_cons, forall_eq_or_imp, List.getLastD_cons]
      constructor
      · rintro ⟨r, ⟨_, _, ⟨b, _, heq⟩ | ⟨a', ha', b, ⟨hb, hstep⟩, heq⟩⟩, hr⟩
        · have := (Prod.mk.inj heq).1; omega
        · have ha'p : a' = prev := (Prod.mk.inj heq).1
          have hba : b = a := (Prod.mk.inj (Prod.mk.inj heq).2).1
          have hbr : b = r := (Prod.mk.inj (Prod.mk.inj heq).2).2
          subst ha'p; subst hba; subst hbr
          obtain ⟨hus, hhead, hpair, hq⟩ := (ih b hb q).mp hr
          refine ⟨⟨hb, hus⟩, fun _ => hstep, fun i hi => ?_, hq⟩
          cases i with
          | zero =>
            have hne : us ≠ [] := by intro h; simp [h] at hi
            simpa using hhead hne
          | succ j =>
            exact hpair j (by simpa using hi)
      · rintro ⟨⟨ha, hus⟩, hhead, hpair, hq⟩
        refine ⟨a, ⟨by omega, by omega, Or.inr ⟨prev, hprev, a, ⟨ha, hhead (by simp)⟩, rfl⟩⟩,
          (ih a ha q).mpr ⟨hus, fun hne => ?_, fun j hj => ?_, hq⟩⟩
        · exact hpair 0 (by have := List.length_pos_of_ne_nil hne; simp; omega)
        · exact hpair (j + 1) (by simpa using hj)
  rw [mem_accepts]
  cases w with
  | nil =>
    simp [efnfNFA]
  | cons a ws =>
    simp only [efnfNFA, List.mem_singleton, List.mem_range, reach_cons, step_iff, List.mem_append,
      List.mem_map, List.mem_flatMap, List.mem_filter]
    constructor
    · rintro ⟨p, rfl, q, _, r, ⟨_, _, ⟨b, hb, heq⟩ | ⟨a', ha', _, _, heq⟩⟩, hr⟩
      · have hba : b = a := (Prod.mk.inj (Prod.mk.inj heq).2).1
        have hbr : b = r := (Prod.mk.inj (Prod.mk.inj heq).2).2
        subst hba; subst hbr
        obtain ⟨hws, hhead, hpair, _⟩ := (hreach_prev b hb ws q).mp hr
        refine ⟨fun x hx => ?_, fun i hi => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hxm
          · exact hb
          · exact hws x hxm
        · cases i with
          | zero =>
            have hne : ws ≠ [] := by intro h; simp [h] at hi
            simpa using hhead hne
          | succ j =>
            exact hpair j (by simpa using hi)
      · have := (Prod.mk.inj heq).1; omega
    · rintro ⟨hall, hpair⟩
      have ha : a < M := hall a List.mem_cons_self
      have hws : ∀ x ∈ ws, x < M := fun x hx => hall x (List.mem_cons_of_mem a hx)
      have hlast_lt : ws.getLastD a < M := by
        clear hpair hall
        induction ws generalizing a with
        | nil => simpa using ha
        | cons x xs ih =>
          rw [List.getLastD_cons]
          exact ih x (hws x List.mem_cons_self) (fun y hy => hws y (List.mem_cons_of_mem x hy))
      refine ⟨M, rfl, ws.getLastD a, by omega, a,
        ⟨by omega, by omega, Or.inl ⟨a, ha, rfl⟩⟩,
        (hreach_prev a ha ws _).mpr ⟨hws, fun hne => ?_, fun j hj => ?_, rfl⟩⟩
      · exact hpair 0 (by have := List.length_pos_of_ne_nil hne; simp; omega)
      · exact hpair (j + 1) (by simpa using hj)

theorem mem_accepts_efnfTupleNFA (M : ℕ) (efnfStep : ℕ → ℕ → Bool) (k : ℕ) (w : List ℕ) :
    w ∈ (efnfTupleNFA M efnfStep k).accepts ↔
      (∀ c ∈ w, c < M ^ k) ∧
      ∀ i < k, (w.map (coordOf M i)) ∈ (efnfNFA M efnfStep).accepts := by
  have hfold : ∀ (idxs : List ℕ),
      w ∈ (idxs.foldr
        (fun i acc => ((efnfNFA M efnfStep).preimageAlpha (M ^ k) (coordOf M i)).inter acc)
        (allBelow (M ^ k))).accepts ↔
        (∀ c ∈ w, c < M ^ k) ∧
        ∀ i ∈ idxs, (w.map (coordOf M i)) ∈ (efnfNFA M efnfStep).accepts := by
    intro idxs
    induction idxs with
    | nil => simp [mem_accepts_allBelow]
    | cons i rest ih =>
      simp only [List.foldr_cons, accepts_inter, Language.mem_inf, mem_accepts_preimageAlpha, ih,
        List.mem_cons, forall_eq_or_imp]
      tauto
  simpa [efnfTupleNFA, List.mem_range] using hfold (List.range k)

theorem mem_accepts_eqTrackNFA (M : ℕ) (efnfStep : ℕ → ℕ → Bool) (k i j : ℕ) (w : List ℕ) :
    w ∈ (eqTrackNFA M efnfStep k i j).accepts ↔
      w ∈ (efnfTupleNFA M efnfStep k).accepts ∧
      ∀ c ∈ w, c < M ^ k ∧ coordOf M i c = coordOf M j c := by
  simp [eqTrackNFA, mem_accepts_filterSymbols]

theorem idRelNFA_eq (M : ℕ) (efnfStep : ℕ → ℕ → Bool) :
    idRelNFA M efnfStep = eqTrackNFA M efnfStep 2 0 1 := by rfl

theorem mem_accepts_complRelNFA (M : ℕ) (efnfStep : ℕ → ℕ → Bool) (k : ℕ) (A : FinNFA)
    (w : List ℕ) :
    w ∈ (complRelNFA M efnfStep k A).accepts ↔
      (∀ c ∈ w, c < M ^ k) ∧ w ∉ A.accepts ∧ w ∈ (efnfTupleNFA M efnfStep k).accepts := by
  simp [complRelNFA, mem_accepts_compl, and_assoc]

theorem mem_accepts_liftRelNFA (M : ℕ) (efnfStep : ℕ → ℕ → Bool) (k : ℕ) (idxs : List ℕ)
    (A : FinNFA) (w : List ℕ) :
    w ∈ (liftRelNFA M efnfStep k idxs A).accepts ↔
      (∀ c ∈ w, c < M ^ k) ∧ w.map (reindexCode M idxs) ∈ A.accepts ∧
      w ∈ (efnfTupleNFA M efnfStep k).accepts := by
  simp [liftRelNFA, mem_accepts_preimageAlpha, and_assoc]

theorem mem_accepts_invRelNFA (M k : ℕ) (A : FinNFA) (w : List ℕ) :
    w ∈ (invRelNFA M k A).accepts ↔
      (∀ c ∈ w, c < M ^ k) ∧ w.map (reindexCode M (List.range k).reverse) ∈ A.accepts := by
  simp [invRelNFA, mem_accepts_preimageAlpha]

theorem mem_accepts_projLastNFA (M k emptyIdx : ℕ) (A : FinNFA) (w : List ℕ) :
    w ∈ (projLastNFA M k emptyIdx A).accepts ↔
      ∃ m u, u ∈ A.accepts ∧ (∀ c ∈ u, c < M ^ (k + 1)) ∧
        u.map (fun c => c % M ^ k) = w ++ List.replicate m (constTupleCode M k emptyIdx) := by
  simp [projLastNFA, mem_accepts_rightQuotientSym, mem_accepts_mapAlpha, mem_accepts_allBelow,
    and_assoc]

theorem mem_accepts_compRelNFA (M emptyIdx : ℕ) (A₁ A₂ : FinNFA) (w : List ℕ) :
    w ∈ (compRelNFA M emptyIdx A₁ A₂).accepts ↔
      ∃ (m : ℕ) (u : List ℕ), (∀ c ∈ u, c < M ^ 3) ∧
        u.map (reindexCode M [0, 1]) ∈ A₁.accepts ∧
        u.map (reindexCode M [1, 2]) ∈ A₂.accepts ∧
        u.map (reindexCode M [0, 2]) = w ++ List.replicate m (emptyIdx + M * emptyIdx) := by
  simp only [compRelNFA, mem_accepts_rightQuotientSym, mem_accepts_mapAlpha, accepts_inter,
    Language.mem_inf, mem_accepts_preimageAlpha]
  constructor
  · rintro ⟨m, u, ⟨⟨h1, hu1⟩, _, hu2⟩, hmap⟩; exact ⟨m, u, h1, hu1, hu2, hmap⟩
  · rintro ⟨m, u, h1, hu1, hu2, hmap⟩; exact ⟨m, u, ⟨⟨h1, hu1⟩, h1, hu2⟩, hmap⟩

theorem mem_accepts_constWordPadNFA (emptyIdx : ℕ) (u w : List ℕ) :
    w ∈ (constWordPadNFA emptyIdx u).accepts ↔
      ∃ m : ℕ, w = u ++ List.replicate m emptyIdx := by
  rw [constWordPadNFA, accepts_concat, Language.mem_mul, accepts_word]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    have hau : a = u := ha
    rw [hau]
    rw [mem_accepts_filterSymbols] at hb
    refine ⟨b.length, congrArg (u ++ ·) ?_⟩
    exact List.eq_replicate_iff.mpr ⟨rfl, fun x hx => by simpa using (hb x hx).2⟩
  · rintro ⟨m, rfl⟩
    refine ⟨u, rfl, List.replicate m emptyIdx, ?_, rfl⟩
    rw [mem_accepts_filterSymbols]
    intro x hx
    rw [List.eq_of_mem_replicate hx]
    simp

theorem mem_accepts_onePairNFA (M emptyIdx : ℕ) (w : List ℕ) :
    w ∈ (onePairNFA M emptyIdx).accepts ↔
      ∀ c ∈ w, c < M ^ 2 ∧ c = emptyIdx + M * emptyIdx := by
  simp [onePairNFA, mem_accepts_filterSymbols]

end FinNFA

namespace FinNFA

/-! ### Primitive Recursiveness of Tuple-Encoded Relation `FinNFA` Builders -/

/-- `coordOf` is primitive recursive. -/
theorem primrec_coordOf {α : Type*} [Primcodable α] {M i c : α → ℕ}
    (hM : Primrec M) (hi : Primrec i) (hc : Primrec c) :
    Primrec fun a => coordOf (M a) (i a) (c a) :=
  Primrec.nat_mod.comp (Primrec.nat_div.comp hc (primrec₂_nat_pow.comp hM hi)) hM

/-- `reindexCode` is primitive recursive. -/
theorem primrec_reindexCode {α : Type*} [Primcodable α]
    {M : α → ℕ} {idxs : α → List ℕ} {c : α → ℕ}
    (hM : Primrec M) (hidxs : Primrec idxs) (hc : Primrec c) :
    Primrec fun a => reindexCode (M a) (idxs a) (c a) := by
  have hrec : Primrec fun a =>
      (idxs a).foldr (fun i acc => coordOf (M a) i (c a) + M a * acc) 0 :=
    Primrec.list_foldr hidxs (Primrec.const 0)
      (Primrec.nat_add.comp
        (primrec_coordOf (hM.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
          (hc.comp Primrec.fst))
        (Primrec.nat_mul.comp (hM.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂
  refine hrec.of_eq fun a => ?_
  induction idxs a with
  | nil => rfl
  | cons i rest ih => simp only [List.foldr_cons, reindexCode, ih]

/-- `constTupleCode` is primitive recursive. -/
theorem primrec_constTupleCode {α : Type*} [Primcodable α] {M k sym : α → ℕ}
    (hM : Primrec M) (hk : Primrec k) (hsym : Primrec sym) :
    Primrec fun a => constTupleCode (M a) (k a) (sym a) := by
  have hrec := Primrec.nat_rec' hk (Primrec.const 0)
    (Primrec.nat_add.comp (hsym.comp Primrec.fst)
      (Primrec.nat_mul.comp (hM.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂
  refine hrec.of_eq fun a => ?_
  induction k a with
  | zero => rfl
  | succ n ih => simp only [constTupleCode, ih]

/-- `efnfNFA` is primitive recursive in `M` and `efnfStep`. -/
theorem primrec_efnfNFA {α : Type*} [Primcodable α]
    {M : α → ℕ} {efnfStep : α → ℕ → ℕ → Bool}
    (hM : Primrec M) (hstep : Primrec fun p : α × ℕ × ℕ => efnfStep p.1 p.2.1 p.2.2) :
    Primrec fun a => efnfNFA (M a) (efnfStep a) :=
  primrec_mk (Primrec.succ.comp hM) (Primrec.list_cons.comp hM (Primrec.const []))
    (Primrec.list_append.comp
      (Primrec.list_map (Primrec.list_range.comp hM)
        ((hM.comp Primrec.fst).pair (Primrec.snd.pair Primrec.snd)).to₂)
      (Primrec.list_flatMap (Primrec.list_range.comp hM)
        (Primrec.list_map
          (primrec_list_filter (Primrec.list_range.comp (hM.comp Primrec.fst))
            (hstep.comp ((Primrec.fst.comp Primrec.fst).pair
              ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂)
          ((Primrec.snd.comp Primrec.fst).pair (Primrec.snd.pair Primrec.snd)).to₂).to₂))
    (Primrec.list_range.comp (Primrec.succ.comp hM))

/-- `efnfTupleNFA` is primitive recursive in `M`, `efnfStep`, and `k`. -/
theorem primrec_efnfTupleNFA {α : Type*} [Primcodable α]
    {M : α → ℕ} {efnfStep : α → ℕ → ℕ → Bool} {k : α → ℕ}
    (hM : Primrec M) (hstep : Primrec fun p : α × ℕ × ℕ => efnfStep p.1 p.2.1 p.2.2)
    (hk : Primrec k) :
    Primrec fun a => efnfTupleNFA (M a) (efnfStep a) (k a) :=
  Primrec.list_foldr (Primrec.list_range.comp hk)
    (primrec_allBelow.comp (primrec₂_nat_pow.comp hM hk))
    (primrec₂_inter.comp
      (primrec_preimageAlpha
        (primrec₂_nat_pow.comp (hM.comp Primrec.fst) (hk.comp Primrec.fst))
        (primrec_coordOf (hM.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂
        (primrec_efnfNFA (efnfStep := fun (p : α × ℕ × FinNFA) => efnfStep p.1)
          (hM.comp Primrec.fst)
          (hstep.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))))
      (Primrec.snd.comp Primrec.snd)).to₂

/-- `filterSymbols` is primitive recursive in `N` and `p`. -/
theorem primrec_filterSymbols {α : Type*} [Primcodable α]
    {N : α → ℕ} {p : α → ℕ → Bool} (hN : Primrec N) (hp : Primrec₂ p) :
    Primrec fun a => filterSymbols (N a) (p a) :=
  primrec_mk (Primrec.const 1) (Primrec.const [0])
    (Primrec.list_map (primrec_list_filter (Primrec.list_range.comp hN) hp)
      ((Primrec.const 0).pair (Primrec.snd.pair (Primrec.const 0))).to₂)
    (Primrec.const [0])

/-- `eqTrackNFA` is primitive recursive. -/
theorem primrec_eqTrackNFA {α : Type*} [Primcodable α]
    {M : α → ℕ} {efnfStep : α → ℕ → ℕ → Bool} {k i j : α → ℕ}
    (hM : Primrec M) (hstep : Primrec fun p : α × ℕ × ℕ => efnfStep p.1 p.2.1 p.2.2)
    (hk : Primrec k) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun a => eqTrackNFA (M a) (efnfStep a) (k a) (i a) (j a) :=
  primrec₂_inter.comp (primrec_efnfTupleNFA hM hstep hk)
    (primrec_filterSymbols (primrec₂_nat_pow.comp hM hk)
      (Primrec.eq.decide.comp
        (primrec_coordOf (hM.comp Primrec.fst) (hi.comp Primrec.fst) Primrec.snd)
        (primrec_coordOf (hM.comp Primrec.fst) (hj.comp Primrec.fst) Primrec.snd)).to₂)

/-- `idRelNFA` is primitive recursive. -/
theorem primrec_idRelNFA {α : Type*} [Primcodable α]
    {M : α → ℕ} {efnfStep : α → ℕ → ℕ → Bool}
    (hM : Primrec M) (hstep : Primrec fun p : α × ℕ × ℕ => efnfStep p.1 p.2.1 p.2.2) :
    Primrec fun a => idRelNFA (M a) (efnfStep a) :=
  primrec_eqTrackNFA hM hstep (Primrec.const 2) (Primrec.const 0) (Primrec.const 1)

/-- `complRelNFA` is primitive recursive. -/
theorem primrec_complRelNFA {α : Type*} [Primcodable α]
    {M : α → ℕ} {efnfStep : α → ℕ → ℕ → Bool} {k : α → ℕ} {A : α → FinNFA}
    (hM : Primrec M) (hstep : Primrec fun p : α × ℕ × ℕ => efnfStep p.1 p.2.1 p.2.2)
    (hk : Primrec k) (hA : Primrec A) :
    Primrec fun a => complRelNFA (M a) (efnfStep a) (k a) (A a) :=
  primrec₂_inter.comp (primrec₂_compl.comp (primrec₂_nat_pow.comp hM hk) hA)
    (primrec_efnfTupleNFA hM hstep hk)

/-- `liftRelNFA` is primitive recursive. -/
theorem primrec_liftRelNFA {α : Type*} [Primcodable α]
    {M : α → ℕ} {efnfStep : α → ℕ → ℕ → Bool} {k : α → ℕ} {idxs : α → List ℕ} {A : α → FinNFA}
    (hM : Primrec M) (hstep : Primrec fun p : α × ℕ × ℕ => efnfStep p.1 p.2.1 p.2.2)
    (hk : Primrec k) (hidxs : Primrec idxs) (hA : Primrec A) :
    Primrec fun a => liftRelNFA (M a) (efnfStep a) (k a) (idxs a) (A a) :=
  primrec₂_inter.comp
    (primrec_preimageAlpha (primrec₂_nat_pow.comp hM hk)
      (primrec_reindexCode (hM.comp Primrec.fst) (hidxs.comp Primrec.fst) Primrec.snd).to₂ hA)
    (primrec_efnfTupleNFA hM hstep hk)

/-- `invRelNFA` is primitive recursive. -/
theorem primrec_invRelNFA {α : Type*} [Primcodable α]
    {M k : α → ℕ} {A : α → FinNFA} (hM : Primrec M) (hk : Primrec k) (hA : Primrec A) :
    Primrec fun a => invRelNFA (M a) (k a) (A a) :=
  primrec_preimageAlpha (primrec₂_nat_pow.comp hM hk)
    (primrec_reindexCode (hM.comp Primrec.fst)
      (Primrec.list_reverse.comp (Primrec.list_range.comp (hk.comp Primrec.fst)))
      Primrec.snd).to₂ hA

/-- `projLastNFA` is primitive recursive. -/
theorem primrec_projLastNFA {α : Type*} [Primcodable α]
    {M k emptyIdx : α → ℕ} {A : α → FinNFA}
    (hM : Primrec M) (hk : Primrec k) (he : Primrec emptyIdx) (hA : Primrec A) :
    Primrec fun a => projLastNFA (M a) (k a) (emptyIdx a) (A a) :=
  primrec₂_rightQuotientSym.comp (primrec_constTupleCode hM hk he)
    (primrec_mapAlpha
      (Primrec.nat_mod.comp Primrec.snd
        (primrec₂_nat_pow.comp (hM.comp Primrec.fst) (hk.comp Primrec.fst))).to₂
      (primrec₂_inter.comp hA
        (primrec_allBelow.comp (primrec₂_nat_pow.comp hM (Primrec.succ.comp hk)))))

/-- `compRelNFA` is primitive recursive. -/
theorem primrec_compRelNFA {α : Type*} [Primcodable α]
    {M emptyIdx : α → ℕ} {A₁ A₂ : α → FinNFA}
    (hM : Primrec M) (he : Primrec emptyIdx) (hA₁ : Primrec A₁) (hA₂ : Primrec A₂) :
    Primrec fun a => compRelNFA (M a) (emptyIdx a) (A₁ a) (A₂ a) :=
  primrec₂_rightQuotientSym.comp
    (Primrec.nat_add.comp he (Primrec.nat_mul.comp hM he))
    (primrec_mapAlpha
      (primrec_reindexCode (hM.comp Primrec.fst) (Primrec.const [0, 2]) Primrec.snd).to₂
      (primrec₂_inter.comp
        (primrec_preimageAlpha (primrec₂_nat_pow.comp hM (Primrec.const 3))
          (primrec_reindexCode (hM.comp Primrec.fst) (Primrec.const [0, 1]) Primrec.snd).to₂ hA₁)
        (primrec_preimageAlpha (primrec₂_nat_pow.comp hM (Primrec.const 3))
          (primrec_reindexCode (hM.comp Primrec.fst) (Primrec.const [1, 2]) Primrec.snd).to₂ hA₂)))

/-- `constWordPadNFA` is primitive recursive. -/
theorem primrec₂_constWordPadNFA : Primrec₂ constWordPadNFA :=
  (primrec₂_concat.comp (primrec_word.comp Primrec.snd)
    (primrec_filterSymbols (Primrec.succ.comp Primrec.fst)
      (Primrec.eq.decide.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).to₂)).to₂

/-- `onePairNFA` is primitive recursive. -/
theorem primrec₂_onePairNFA : Primrec₂ onePairNFA :=
  (primrec_filterSymbols (primrec₂_nat_pow.comp Primrec.fst (Primrec.const 2))
    (Primrec.eq.decide.comp Primrec.snd
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.snd.comp Primrec.fst)))).to₂).to₂

end FinNFA

end Papers.arxiv_2507_15733

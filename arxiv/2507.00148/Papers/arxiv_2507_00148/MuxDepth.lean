module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepu Benson, Balagopal Komarath, Nikhil
   Mande, Sai Soumya Nalli, Jayalal Sarma, Karteek Sreenivasaiah, "Sensitivity and Query
   Complexity under Uncertainty", arXiv:2507.00148, https://arxiv.org/abs/2507.00148. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00148.Defs

/-!
# Exact Deterministic `u`-Query Depth of `MUX_n` (Section 4.2)

This module formalizes the deterministic part of Section 4.2 of *Sensitivity and Query Complexity
under Uncertainty* (`arXiv:2507.00148`):

- Algorithm 2 (`AdvMuxState`, `AdvMuxState.step`) and its invariants.
- Claim 4.1 (`AdvMuxState.claim_datainout`) and Claim 4.2 (`AdvMuxState.claim_nounqueriedud`).
- Claim 4.3 (`AdvMuxState.claim_allsel_counterexample` and `AdvMuxState.claim_allsel_of_rChanged`):
  formalization note refuting Claim 4.3 as stated when `U_d \ Q_d` becomes empty via a selector
  query, together with the sharp repair proving `|Q_s| + |Q_d| ≥ 2^k + n` in both cases.
- Theorem 4.5 (`thm_muxevasive`): `D_{u, k}(MUX_n) = min (2^k + n) (2^n + n)`.
- Theorem 1.3 (`thm_muxdepth`): `D_u(MUX_n) = 2^n + n`.
-/

public section

namespace Papers.arxiv_2507_00148

open Finset

/-! ## Section 4.2: Adversarial Responder (Algorithm 2) and Exact `MUX_n` Depth -/

/-- Selector part of an input to `MUX_n`. -/
@[expose] noncomputable def muxSelV {n : ℕ} (z : K3String (n + 2 ^ n)) : K3String n :=
  fun i => z (muxIdxEquiv n (Sum.inl i))

/-- Data part of an input to `MUX_n`. -/
@[expose] noncomputable def muxDataV {n : ℕ} (z : K3String (n + 2 ^ n)) : Cslib.BitString n → K3 :=
  fun s => z (muxIdxEquiv n (Sum.inr s))

/-- Build a `MUX_n` input from selector `α` and data `d`. -/
@[expose] noncomputable def mkMuxV {n : ℕ} (α : K3String n) (d : Cslib.BitString n → K3) :
    K3String (n + 2 ^ n) :=
  fun k => match (muxIdxEquiv n).symm k with
    | Sum.inl i => α i
    | Sum.inr s => d s

/-- Selector projection of `muxSelV`. -/
theorem muxSelV_apply {n : ℕ} (z : K3String (n + 2 ^ n)) (i : Fin n) :
    muxSelV z i = z (muxIdxEquiv n (Sum.inl i)) := rfl

/-- Data projection of `muxDataV`. -/
theorem muxDataV_apply {n : ℕ} (z : K3String (n + 2 ^ n)) (s : Cslib.BitString n) :
    muxDataV z s = z (muxIdxEquiv n (Sum.inr s)) := rfl

/-- Coordinatewise evaluation of `mkMuxV`. -/
theorem mkMuxV_apply {n : ℕ} (α : K3String n) (d : Cslib.BitString n → K3) (k : Fin (n + 2 ^ n)) :
    mkMuxV α d k = match (muxIdxEquiv n).symm k with | Sum.inl i => α i | Sum.inr s => d s := rfl

theorem hazardFreeExt_muxFun_eq {n : ℕ} (α : K3String n) (d : Cslib.BitString n → K3) :
    hazardFreeExt (muxFun n) (mkMuxV α d) =
      if ∀ s ∈ resolutions α, d s = .false then .false
      else if ∀ s ∈ resolutions α, d s = .true then .true
      else .unknown := by
  have hres : ∀ y : Cslib.BitString (n + 2 ^ n), y ∈ resolutions (mkMuxV α d) ↔
      (fun i => y (muxIdxEquiv n (Sum.inl i))) ∈ resolutions α ∧
        ∀ s : Cslib.BitString n, ∀ b : Bool, d s = .ofBool b →
          y (muxIdxEquiv n (Sum.inr s)) = b := by
    intro y
    simp only [mem_resolutions_iff]
    constructor
    · intro h
      exact ⟨fun i b hi => h (muxIdxEquiv n (Sum.inl i)) b (by simp [mkMuxV, hi]),
        fun s b hs => h (muxIdxEquiv n (Sum.inr s)) b (by simp [mkMuxV, hs])⟩
    · rintro ⟨h1, h2⟩ k b hk
      have heq : k = muxIdxEquiv n ((muxIdxEquiv n).symm k) := (Equiv.apply_symm_apply _ k).symm
      rw [heq]
      cases hsym : (muxIdxEquiv n).symm k with
      | inl i =>
        rw [heq] at hk; simp only [mkMuxV, hsym, Equiv.symm_apply_apply] at hk; exact h1 i b hk
      | inr s =>
        rw [heq] at hk; simp only [mkMuxV, hsym, Equiv.symm_apply_apply] at hk; exact h2 s b hk
  split_ifs with h0 h1
  · rw [hazardFreeExt_eq_false_iff]
    intro y hy
    obtain ⟨hs, hd⟩ := (hres y).mp hy
    exact hd _ false (h0 _ hs)
  · rw [hazardFreeExt_eq_true_iff]
    intro y hy
    obtain ⟨hs, hd⟩ := (hres y).mp hy
    exact hd _ true (h1 _ hs)
  · rw [hazardFreeExt_eq_unknown_iff]
    push Not at h0 h1
    obtain ⟨s0, hs0, hds0⟩ := h1
    obtain ⟨s1, hs1, hds1⟩ := h0
    refine ⟨⟨fun k => match (muxIdxEquiv n).symm k with
        | Sum.inl i => s0 i
        | Sum.inr s => (d s).toOption.getD false,
      (hres _).mpr ⟨by simpa using hs0, fun s b hs => by cases b <;> simp [hs]⟩, ?_⟩,
      ⟨fun k => match (muxIdxEquiv n).symm k with
        | Sum.inl i => s1 i
        | Sum.inr s => (d s).toOption.getD true,
      (hres _).mpr ⟨by simpa using hs1, fun s b hs => by cases b <;> simp [hs]⟩, ?_⟩⟩
    · simp only [muxFun_apply, Equiv.symm_apply_apply]
      cases hds : d s0 <;> simp_all
    · simp only [muxFun_apply, Equiv.symm_apply_apply]
      cases hds : d s1 <;> simp_all

/-- State of the adversarial `u`-query responder for `MUX_n` (Algorithm 2 of `arXiv:2507.00148`). -/
@[ext] structure AdvMuxState (n : ℕ) where
  /-- Queried selector bits (`Q_s`). -/
  Qs : Finset (Fin n)
  /-- Queried selector bits answered `0` or `1` (`C_s`). -/
  Cs : Finset (Fin n)
  /-- Queried data bits (`Q_d`). -/
  Qd : Finset (Cslib.BitString n)
  /-- Remaining active data bits (`U_d`). -/
  Ud : Finset (Cslib.BitString n)
  /-- Current target data index (`r`). -/
  r : Cslib.BitString n
  /-- Whether line 619 (`U_d \ Q_d = {x_s}`) has fired (setting `r` and returning `0`). -/
  rChanged : Bool
  /-- Answer returned for each queried selector bit. -/
  selAns : Fin n → K3
  /-- Answer returned for each queried data bit. -/
  dataAns : Cslib.BitString n → K3

namespace AdvMuxState

/-- Initial state of Algorithm 2. -/
@[expose] def init (n : ℕ) : AdvMuxState n where
  Qs := ∅
  Cs := ∅
  Qd := ∅
  Ud := Finset.univ
  r := fun _ => true
  rChanged := false
  selAns := fun _ => .unknown
  dataAns := fun _ => .true

/-- One step of Algorithm 2 (lines 607–627), returning the updated state and answer. -/
@[expose] noncomputable def step {n : ℕ} (k : ℕ) (st : AdvMuxState n) (q : Fin (n + 2 ^ n)) :
    AdvMuxState n × K3 :=
  match (muxIdxEquiv n).symm q with
  | Sum.inl i =>
    if i ∈ st.Qs then (st, st.selAns i)
    else
      let Qs' := insert i st.Qs
      if Qs'.card ≤ k then
        ({ st with Qs := Qs', selAns := Function.update st.selAns i .unknown }, .unknown)
      else
        let ans : K3 := .ofBool (st.r i)
        ({ st with
            Qs := Qs'
            Cs := insert i st.Cs
            Ud := st.Ud.filter fun b => b i = st.r i
            selAns := Function.update st.selAns i ans }, ans)
  | Sum.inr s =>
    if s ∈ st.Qd then (st, st.dataAns s)
    else if st.Ud \ st.Qd = {s} then
      ({ st with
          r := s
          rChanged := true
          Qd := insert s st.Qd
          dataAns := Function.update st.dataAns s .false }, .false)
    else
      ({ st with
          Qd := insert s st.Qd
          dataAns := Function.update st.dataAns s .true }, .true)

/-- Combined invariants (1)–(6) of Algorithm 2 plus the repair invariant for Claim 4.3. -/
def Inv {n : ℕ} (k : ℕ) (st : AdvMuxState n) : Prop :=
  st.Cs ⊆ st.Qs ∧
  (st.Qs.card ≤ k → st.Cs = ∅) ∧
  (k < st.Qs.card → st.Cs.card + k = st.Qs.card) ∧
  (∀ i ∈ st.Qs \ st.Cs, st.selAns i = .unknown) ∧
  (∀ i ∈ st.Cs, st.selAns i = .ofBool (st.r i)) ∧
  st.Ud = (Finset.univ.filter fun b : Cslib.BitString n => ∀ i ∈ st.Cs, b i = st.r i) ∧
  (st.rChanged = false → ∀ s ∈ st.Qd, st.dataAns s = .true) ∧
  (st.rChanged = true → st.Ud ⊆ st.Qd ∧ st.r ∈ st.Qd ∧ st.dataAns st.r = .false ∧
    ∀ s ∈ st.Qd, s ≠ st.r → st.dataAns s = .true) ∧
  (st.Ud ⊆ st.Qd → st.rChanged = true ∨ st.Cs.Nonempty)

/-- Input `z` is consistent with the answers given so far in `st`. -/
def Consistent {n : ℕ} (st : AdvMuxState n) (z : K3String (n + 2 ^ n)) : Prop :=
  (∀ i ∈ st.Qs, muxSelV z i = st.selAns i) ∧
  (∀ s ∈ st.Qd, muxDataV z s = st.dataAns s)

theorem inv_init (n k : ℕ) : (init n).Inv k := by
  refine ⟨Finset.empty_subset _, fun _ => rfl, fun h => by simp [init] at h,
    by simp [init], by simp [init], by simp [init], by simp [init], by simp [init], fun h => ?_⟩
  have : (fun _ : Fin n => true) ∈ (∅ : Finset (Cslib.BitString n)) := h (Finset.mem_univ _)
  simp at this

theorem inv_step {n : ℕ} (k : ℕ) {st : AdvMuxState n} (hinv : st.Inv k)
    (q : Fin (n + 2 ^ n)) : (st.step k q).1.Inv k := by
  obtain ⟨hCsub, hC0, hCk, hselU, hselC, hUd, hrc0, hrc1, hrep⟩ := hinv
  unfold step
  cases hq : (muxIdxEquiv n).symm q with
  | inl i =>
    dsimp only
    by_cases hiQ : i ∈ st.Qs
    · simp only [hiQ, ↓reduceIte]; exact ⟨hCsub, hC0, hCk, hselU, hselC, hUd, hrc0, hrc1, hrep⟩
    · simp only [hiQ, ↓reduceIte]
      have hcard : (insert i st.Qs).card = st.Qs.card + 1 := Finset.card_insert_of_notMem hiQ
      by_cases hle : (insert i st.Qs).card ≤ k
      · simp only [hle, ↓reduceIte]
        dsimp only [Inv]
        rw [hcard] at hle
        have hCemp : st.Cs = ∅ := hC0 (by omega)
        refine ⟨hCsub.trans (Finset.subset_insert _ _), fun _ => hCemp,
          fun h => absurd h (by omega), fun j hj => ?_,
          fun j hj => by rw [hCemp] at hj; simp at hj, hUd, hrc0, hrc1, hrep⟩
        rw [hCemp, Finset.sdiff_empty] at hj
        by_cases hji : j = i
        · subst hji; simp
        · have hjQ : j ∈ st.Qs \ st.Cs := by
            rw [hCemp, Finset.sdiff_empty]
            exact (Finset.mem_insert.mp hj).resolve_left hji
          simp [hji, hselU j hjQ]
      · simp only [hle, ↓reduceIte]
        dsimp only [Inv]
        rw [hcard] at hle
        have hiC : i ∉ st.Cs := fun h => hiQ (hCsub h)
        have hCcard : (insert i st.Cs).card = st.Cs.card + 1 := Finset.card_insert_of_notMem hiC
        refine ⟨Finset.insert_subset_insert i hCsub, fun h => absurd h (by omega), fun _ => ?_,
          fun j hj => ?_, fun j hj => ?_, ?_, hrc0,
          fun h => let ⟨hsub, hrQ, hdr, hrest⟩ := hrc1 h
            ⟨(Finset.filter_subset _ _).trans hsub, hrQ, hdr, hrest⟩,
          fun _ => Or.inr ⟨i, Finset.mem_insert_self _ _⟩⟩
        · by_cases hQk : st.Qs.card ≤ k
          · have hQeq : st.Qs.card = k := by omega
            have hC0' := hC0 hQk
            rw [hCcard, hC0', Finset.card_empty, hcard, hQeq]
            omega
          · have := hCk (by omega); omega
        · rw [Finset.mem_sdiff] at hj
          have hji : j ≠ i := fun heq => hj.2 (heq ▸ Finset.mem_insert_self _ _)
          have hjQ : j ∈ st.Qs := (Finset.mem_insert.mp hj.1).resolve_left hji
          have hjC : j ∉ st.Cs := fun h => hj.2 (Finset.mem_insert_of_mem h)
          simp [hji, hselU j (Finset.mem_sdiff.mpr ⟨hjQ, hjC⟩)]
        · by_cases hji : j = i
          · subst hji; simp
          · simp [hji, hselC j ((Finset.mem_insert.mp hj).resolve_left hji)]
        · ext b
          rw [Finset.mem_filter, hUd, Finset.mem_filter, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, Finset.mem_insert, forall_eq_or_imp, and_comm]
  | inr s =>
    dsimp only
    by_cases hsQ : s ∈ st.Qd
    · simp only [hsQ, ↓reduceIte]; exact ⟨hCsub, hC0, hCk, hselU, hselC, hUd, hrc0, hrc1, hrep⟩
    · simp only [hsQ, ↓reduceIte]
      by_cases hsing : st.Ud \ st.Qd = {s}
      · simp only [hsing, ↓reduceIte]
        dsimp only [Inv]
        have hsUd : s ∈ st.Ud :=
          (Finset.mem_sdiff.mp (by rw [hsing]; exact Finset.mem_singleton_self s)).1
        have hsr : ∀ i ∈ st.Cs, s i = st.r i := by
          rw [hUd, Finset.mem_filter] at hsUd; exact hsUd.2
        have hrc_was : st.rChanged = false := by
          cases hrc : st.rChanged
          · rfl
          · have hsub := (hrc1 hrc).1
            have : st.Ud \ st.Qd = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hsub
            rw [this] at hsing; exact absurd hsing.symm (Finset.singleton_ne_empty s)
        have hUd_sub : st.Ud ⊆ insert s st.Qd := fun b hb => by
          by_cases hbQ : b ∈ st.Qd
          · exact Finset.mem_insert_of_mem hbQ
          · have : b ∈ ({s} : Finset _) := by rw [← hsing]; exact Finset.mem_sdiff.mpr ⟨hb, hbQ⟩
            exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp this))
        refine ⟨hCsub, hC0, hCk, hselU, fun i hi => by rw [hselC i hi, hsr i hi], ?_,
          (fun h => by cases h), fun _ => ⟨hUd_sub, Finset.mem_insert_self _ _, by simp,
            fun t ht hts => by
              have htQ : t ∈ st.Qd := (Finset.mem_insert.mp ht).resolve_left hts
              simp [hts, hrc0 hrc_was t htQ]⟩, fun _ => Or.inl rfl⟩
        rw [hUd]; ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h i hi => (h i hi).trans (hsr i hi).symm,
          fun h i hi => (h i hi).trans (hsr i hi)⟩
      · simp only [hsing, ↓reduceIte]
        refine ⟨hCsub, hC0, hCk, hselU, hselC, hUd, fun h t ht => ?_, fun h => ?_, fun hsub => ?_⟩
        · by_cases hts : t = s
          · subst hts; simp
          · simp [hts, hrc0 h t ((Finset.mem_insert.mp ht).resolve_left hts)]
        · obtain ⟨hsub, hrQ, hdr, hrest⟩ := hrc1 h
          have hrs : st.r ≠ s := fun heq => hsQ (heq ▸ hrQ)
          exact ⟨hsub.trans (Finset.subset_insert _ _), Finset.mem_insert_of_mem hrQ,
            by simp [hrs, hdr], fun t ht htr => by
              by_cases hts : t = s
              · subst hts; simp
              · simp [hts, hrest t ((Finset.mem_insert.mp ht).resolve_left hts) htr]⟩
        · have hsub_old : st.Ud ⊆ st.Qd := by
            by_contra hnot
            obtain ⟨b, hb⟩ := Finset.not_subset.mp hnot
            have hb_s : b = s := by
              have := hsub hb.1
              exact (Finset.mem_insert.mp this).resolve_right hb.2
            have heq : st.Ud \ st.Qd = {s} := by
              ext t
              simp only [Finset.mem_sdiff, Finset.mem_singleton]
              constructor
              · rintro ⟨htU, htQ⟩
                exact (Finset.mem_insert.mp (hsub htU)).resolve_right htQ
              · rintro rfl; subst hb_s; exact hb
            exact hsing heq
          exact hrep hsub_old

/-- Partial assignment on selector bits derived from `st` has at most `k` `unknown`s when extended
by definite values. -/
private theorem unknownCount_sel_le {n : ℕ} {k : ℕ} {st : AdvMuxState n} (hinv : st.Inv k)
    (α : K3String n) (hαQ : ∀ i ∈ st.Qs, α i = st.selAns i)
    (hαU : ∀ i, i ∉ st.Qs → α i ≠ .unknown) :
    unknownCount α ≤ k := by
  obtain ⟨hCsub, hC0, hCk, hselU, hselC, _, _, _, _⟩ := hinv
  have hsub : (Finset.univ.filter fun i : Fin n => α i = .unknown) ⊆ st.Qs \ st.Cs := by
    intro i hi
    have hu : α i = .unknown := (Finset.mem_filter.mp hi).2
    have hiQ : i ∈ st.Qs := by by_contra h; exact hαU i h hu
    have hiC : i ∉ st.Cs := fun h => by
      have := (hαQ i hiQ).symm.trans hu
      rw [hselC i h] at this
      exact Cslib.Logic.Kleene.Value.ofBool_ne_unknown _ this
    exact Finset.mem_sdiff.mpr ⟨hiQ, hiC⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hCsub] at hle
  change (Finset.univ.filter fun i : Fin n => α i = .unknown).card ≤ k
  by_cases hQk : st.Qs.card ≤ k
  · rw [hC0 hQk, Finset.card_empty] at hle; omega
  · have := hCk (by omega); omega

/-- **Claim 4.1 (`claim:datainout`) of `arXiv:2507.00148`**:
If `Q_s ≠ [n]` and `b ∈ U_d`, there exist selector extensions `x, y ∈ K3String n` with at most `k`
uncertain bits, consistent with `st`, such that `b ∉ Res(x)` and `b ∈ Res(y)`. -/
theorem claim_datainout {n : ℕ} {k : ℕ} {st : AdvMuxState n} (hinv : st.Inv k)
    (hQs : st.Qs ≠ Finset.univ) {b : Cslib.BitString n} (hb : b ∈ st.Ud) :
    (∃ x : K3String n, (∀ i ∈ st.Qs, x i = st.selAns i) ∧ unknownCount x ≤ k ∧
      b ∉ resolutions x) ∧
    (∃ y : K3String n, (∀ i ∈ st.Qs, y i = st.selAns i) ∧ unknownCount y ≤ k ∧
      b ∈ resolutions y) := by
  have ⟨hCsub, _, _, hselU, hselC, hUd, _, _, _⟩ := hinv
  have ⟨j₀, hj₀⟩ : ∃ j, j ∉ st.Qs := by
    by_contra h; push Not at h; exact hQs (Finset.eq_univ_iff_forall.mpr h)
  have hbC : ∀ i ∈ st.Cs, b i = st.r i := by rw [hUd, Finset.mem_filter] at hb; exact hb.2
  constructor
  · let x : K3String n := fun i => if i ∈ st.Qs then st.selAns i else .ofBool (!b i)
    refine ⟨x, fun i hi => by simp [x, hi],
      unknownCount_sel_le hinv x (fun i hi => by simp [x, hi])
        (fun i hi => by
          simp only [x, hi, ↓reduceIte]
          exact Cslib.Logic.Kleene.Value.ofBool_ne_unknown (!b i)),
      fun hmem => ?_⟩
    have hxj0 : x j₀ = .ofBool (!b j₀) := by simp [x, hj₀]
    have hbj0 := mem_resolutions_iff.mp hmem j₀ (!b j₀) hxj0
    cases h : b j₀ <;> simp [h] at hbj0
  · let y : K3String n := fun i => if i ∈ st.Qs then st.selAns i else .ofBool (b i)
    refine ⟨y, fun i hi => by simp [y, hi],
      unknownCount_sel_le hinv y (fun i hi => by simp [y, hi])
        (fun i hi => by simp [y, hi, Cslib.Logic.Kleene.Value.ofBool_ne_unknown]),
      mem_resolutions_iff.mpr fun i c hyi => ?_⟩
    by_cases hiQ : i ∈ st.Qs
    · by_cases hiC : i ∈ st.Cs
      · simp only [y, hiQ, ↓reduceIte, hselC i hiC, Cslib.Logic.Kleene.Value.ofBool_inj] at hyi
        exact (hbC i hiC).trans hyi
      · simp only [y, hiQ, ↓reduceIte, hselU i (Finset.mem_sdiff.mpr ⟨hiQ, hiC⟩)] at hyi
        exact absurd hyi (Cslib.Logic.Kleene.Value.unknown_ne_ofBool c)
    · simp only [y, hiQ, ↓reduceIte, Cslib.Logic.Kleene.Value.ofBool_inj] at hyi; exact hyi

/-- **Claim 4.2 (`claim:nounqueriedud`) of `arXiv:2507.00148`**:
If a leaf outputting `v` is consistent with `st` for all inputs having `≤ k` unknowns, then
`U_d \ Q_d` must be empty. -/
theorem claim_nounqueriedud {n : ℕ} {k : ℕ} {st : AdvMuxState n} (hinv : st.Inv k)
    {v : K3}
    (hleaf : ∀ z : K3String (n + 2 ^ n), st.Consistent z → unknownCount z ≤ k →
      hazardFreeExt (muxFun n) z = v) :
    st.Ud \ st.Qd = ∅ := by
  by_contra hne
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨hbU, hbQ⟩ := Finset.mem_sdiff.mp hb
  have hrc0 : st.rChanged = false := by
    cases hrc : st.rChanged
    · rfl
    · exact absurd (hinv.2.2.2.2.2.2.2.1 hrc |>.1 hbU) hbQ
  have hdata1 : ∀ s ∈ st.Qd, st.dataAns s = .true := hinv.2.2.2.2.2.2.1 hrc0
  have hbC : ∀ i ∈ st.Cs, b i = st.r i := by
    rw [hinv.2.2.2.2.2.1, Finset.mem_filter] at hbU; exact hbU.2
  let α : K3String n := fun i => if i ∈ st.Qs then st.selAns i else .ofBool (b i)
  have hαQ : ∀ i ∈ st.Qs, α i = st.selAns i := fun i hi => by simp [α, hi]
  have hαU : unknownCount α ≤ k := unknownCount_sel_le hinv α hαQ
    (fun i hi => by simp [α, hi, Cslib.Logic.Kleene.Value.ofBool_ne_unknown])
  have hb_res : b ∈ resolutions α := mem_resolutions_iff.mpr fun i c hαi => by
    by_cases hiQ : i ∈ st.Qs
    · by_cases hiC : i ∈ st.Cs
      · simp only [α, hiQ, ↓reduceIte, hinv.2.2.2.2.1 i hiC,
          Cslib.Logic.Kleene.Value.ofBool_inj] at hαi
        exact (hbC i hiC).trans hαi
      · simp only [α, hiQ, ↓reduceIte, hinv.2.2.2.1 i (Finset.mem_sdiff.mpr ⟨hiQ, hiC⟩)] at hαi
        exact absurd hαi (Cslib.Logic.Kleene.Value.unknown_ne_ofBool c)
    · simp only [α, hiQ, ↓reduceIte, Cslib.Logic.Kleene.Value.ofBool_inj] at hαi; exact hαi
  have hcnt_mk : ∀ d : Cslib.BitString n → K3, (∀ s, d s ≠ .unknown) →
      unknownCount (mkMuxV α d) = unknownCount α := fun d hd => by
    symm
    refine Finset.card_bij (fun i _ => muxIdxEquiv n (Sum.inl i)) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [mkMuxV, (Finset.mem_filter.mp hi).2]⟩
    · intro i1 _ i2 _ heq
      exact Sum.inl.inj ((muxIdxEquiv n).injective heq)
    · intro j hj
      have hju := (Finset.mem_filter.mp hj).2
      cases hsym : (muxIdxEquiv n).symm j with
      | inl i =>
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [mkMuxV, hsym] using hju⟩, ?_⟩
        rw [← hsym, Equiv.apply_symm_apply]
      | inr s => simp only [mkMuxV, hsym] at hju; exact absurd hju (hd s)
  let z1 := mkMuxV α (fun _ => .true)
  let z0 := mkMuxV α (fun s => if s = b then .false else .true)
  have hz1_con : st.Consistent z1 := ⟨fun i hi => by simp [z1, muxSelV, mkMuxV, hαQ i hi],
    fun s hs => by simp [z1, muxDataV, mkMuxV, hdata1 s hs]⟩
  have hz0_con : st.Consistent z0 := ⟨fun i hi => by simp [z0, muxSelV, mkMuxV, hαQ i hi],
    fun s hs => by
      have hsb : s ≠ b := fun h => hbQ (h ▸ hs)
      simp [z0, muxDataV, mkMuxV, hsb, hdata1 s hs]⟩
  have hv1 : hazardFreeExt (muxFun n) z1 = .true := by
    rw [hazardFreeExt_muxFun_eq]
    have hnot0 : ¬ ∀ s ∈ resolutions α, (Cslib.Logic.Kleene.Value.true : K3) = .false :=
      fun h => by have := h b hb_res; cases this
    simp only [hnot0, ↓reduceIte, implies_true]
  have hv0 : hazardFreeExt (muxFun n) z0 ≠ .true := by
    rw [hazardFreeExt_muxFun_eq]
    have hnot1 : ¬ ∀ s ∈ resolutions α,
        (if s = b then Cslib.Logic.Kleene.Value.false else .true) = .true := fun h => by
      have := h b hb_res; simp at this
    split_ifs <;> decide
  have h1 := hleaf z1 hz1_con (by rw [hcnt_mk _ (fun _ => by decide)]; exact hαU)
  have h0 := hleaf z0 hz0_con (by rw [hcnt_mk _ (fun s => by split_ifs <;> decide)]; exact hαU)
  exact hv0 (h0.trans (h1.symm.trans hv1))

/-- **Formalization Note — Counterexample to Claim 4.3 (`claim:allsel`) as stated**:
Against Algorithm 2 with `n = 2, k = 0`, querying `x_{11}`, `x_{10}`, and `s_0` reaches a state
satisfying all invariants with `U_d \ Q_d = ∅`, `Q_s = {0} ≠ [2]`, and on which every consistent
input with `0` uncertain bits has `MUX̃_2(z) = 1` (so the querier can validly output `1` without
having queried `s_1`). -/
theorem claim_allsel_counterexample :
    ∃ st : AdvMuxState 2,
      st.Inv 0 ∧ st.Ud \ st.Qd = ∅ ∧ st.Qs ≠ Finset.univ ∧
        ∀ z : K3String (2 + 2 ^ 2), st.Consistent z → unknownCount z ≤ 0 →
          hazardFreeExt (muxFun 2) z = .true := by
  let s11 : Cslib.BitString 2 := fun _ => true
  let s10 : Cslib.BitString 2 := fun i => decide (i = 0)
  let s00 : Cslib.BitString 2 := fun _ => false
  let st0 := AdvMuxState.init 2
  let st1 := (st0.step 0 (muxIdxEquiv 2 (Sum.inr s11))).1
  let st2 := (st1.step 0 (muxIdxEquiv 2 (Sum.inr s10))).1
  let st3 := (st2.step 0 (muxIdxEquiv 2 (Sum.inl 0))).1
  have hinv3 : st3.Inv 0 :=
    AdvMuxState.inv_step 0
      (AdvMuxState.inv_step 0 (AdvMuxState.inv_step 0 (AdvMuxState.inv_init 2 0) _) _) _
  have h10ne11 : s10 ≠ s11 := fun he => by have := congrFun he 1; simp [s10, s11] at this
  have h00ne11 : s00 ≠ s11 := fun he => by have := congrFun he 0; simp [s00, s11] at this
  have h00ne10 : s00 ≠ s10 := fun he => by have := congrFun he 0; simp [s00, s10] at this
  have hne0 : (Finset.univ : Finset (Cslib.BitString 2)) ≠ {s11} := by
    intro h; have := Finset.ext_iff.mp h s10; simp [h10ne11] at this
  have hst1_Qd : st1.Qd = {s11} := by
    dsimp only [st1, st0, AdvMuxState.step, AdvMuxState.init]
    simp [hne0]
  have hst1_Ud : st1.Ud = Finset.univ := by
    dsimp only [st1, st0, AdvMuxState.step, AdvMuxState.init]
    simp [hne0]
  have hst1_Qs : st1.Qs = ∅ := by
    dsimp only [st1, st0, AdvMuxState.step, AdvMuxState.init]
    simp [hne0]
  have hst1_r : st1.r = fun _ => true := by
    dsimp only [st1, st0, AdvMuxState.step, AdvMuxState.init]
    simp [hne0]
  have hst1_rc : st1.rChanged = false := by
    dsimp only [st1, st0, AdvMuxState.step, AdvMuxState.init]
    simp [hne0]
  have hnot10 : s10 ∉ st1.Qd := by rw [hst1_Qd, Finset.mem_singleton]; exact h10ne11
  have hne1 : st1.Ud \ st1.Qd ≠ {s10} := by
    intro h
    have hmem : s00 ∈ st1.Ud \ st1.Qd := by
      rw [hst1_Ud, hst1_Qd]; simp [h00ne11]
    rw [h, Finset.mem_singleton] at hmem; exact h00ne10 hmem
  have hst2_Qd : st2.Qd = {s10, s11} := by
    dsimp only [st2, AdvMuxState.step]
    simp only [Equiv.symm_apply_apply, hnot10, hne1, ↓reduceIte]
    rw [hst1_Qd]
  have hst2_Qs : st2.Qs = ∅ := by
    dsimp only [st2, AdvMuxState.step]
    simp only [Equiv.symm_apply_apply, hnot10, hne1, ↓reduceIte]
    exact hst1_Qs
  have hst2_r : st2.r = fun _ => true := by
    dsimp only [st2, AdvMuxState.step]
    simp only [Equiv.symm_apply_apply, hnot10, hne1, ↓reduceIte]
    exact hst1_r
  have hst2_rc : st2.rChanged = false := by
    dsimp only [st2, AdvMuxState.step]
    simp only [Equiv.symm_apply_apply, hnot10, hne1, ↓reduceIte]
    exact hst1_rc
  have hst3_Qd : st3.Qd = {s10, s11} := by
    dsimp only [st3, AdvMuxState.step]; simp [hst2_Qd, hst2_Qs]
  have hst3_Qs : st3.Qs = {0} := by
    dsimp only [st3, AdvMuxState.step]; simp [hst2_Qs]
  have hst3_Cs : (0 : Fin 2) ∈ st3.Cs := by
    dsimp only [st3, AdvMuxState.step]; simp [hst2_Qs]
  have hst3_r0 : st3.r 0 = true := by
    dsimp only [st3, AdvMuxState.step]; simp [hst2_Qs, hst2_r]
  have hst3_rc : st3.rChanged = false := by
    dsimp only [st3, AdvMuxState.step]; simp [hst2_Qs, hst2_rc]
  have hUd3 : st3.Ud ⊆ st3.Qd := by
    intro b hb
    rw [hinv3.2.2.2.2.2.1, Finset.mem_filter] at hb
    have hb0 : b 0 = true := (hb.2 0 hst3_Cs).trans hst3_r0
    rw [hst3_Qd]
    cases hb1 : b 1
    · exact Finset.mem_insert.mpr (Or.inl (funext fun i => by fin_cases i <;> simp [s10, hb0, hb1]))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
        (funext fun i => by fin_cases i <;> simp [s11, hb0, hb1])))
  refine ⟨st3, hinv3, Finset.sdiff_eq_empty_iff_subset.mpr hUd3, ?_, ?_⟩
  · intro heq
    have hcard : st3.Qs.card = 2 := by rw [heq, Finset.card_univ, Fintype.card_fin]
    rw [hst3_Qs, Finset.card_singleton] at hcard; omega
  · intro z hcon _
    have hz_eq : z = mkMuxV (muxSelV z) (muxDataV z) := by
      funext k
      have heq := (Equiv.apply_symm_apply (muxIdxEquiv 2) k).symm
      conv_lhs => rw [heq]
      cases hsym : (muxIdxEquiv 2).symm k with
      | inl i => simp [mkMuxV, muxSelV, hsym]
      | inr s => simp [mkMuxV, muxDataV, hsym]
    rw [hz_eq, hazardFreeExt_muxFun_eq]
    have hall1 : ∀ s ∈ resolutions (muxSelV z), muxDataV z s = .true := fun s hs => by
      have hsU : s ∈ st3.Ud := by
        rw [hinv3.2.2.2.2.2.1, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i hiC => ?_⟩
        have hiQ : i ∈ st3.Qs := hinv3.1 hiC
        have hzi := hcon.1 i hiQ
        rw [hinv3.2.2.2.2.1 i hiC] at hzi
        exact mem_resolutions_iff.mp hs i (st3.r i) hzi
      exact (hcon.2 s (hUd3 hsU)).trans (hinv3.2.2.2.2.2.2.1 hst3_rc s (hUd3 hsU))
    have hnot0' : ¬ ∀ s ∈ resolutions (muxSelV z), muxDataV z s = .false := by
      obtain ⟨s', hs'⟩ := resolutions_nonempty (muxSelV z)
      intro h; have := h s' hs'; rw [hall1 s' hs'] at this; cases this
    split_ifs; rfl

/-- **Sharp repair of Claim 4.3 (`claim:allsel`)**:
Whenever line 619 fired (`st.rChanged = true`), any consistent leaf forces `Q_s = [n]`. -/
theorem claim_allsel_of_rChanged {n : ℕ} {k : ℕ} {st : AdvMuxState n} (hinv : st.Inv k)
    (hrc : st.rChanged = true) {v : K3}
    (hleaf : ∀ z : K3String (n + 2 ^ n), st.Consistent z → unknownCount z ≤ k →
      hazardFreeExt (muxFun n) z = v) :
    st.Qs = Finset.univ := by
  by_contra hQs
  obtain ⟨_, hrQ, hdr, hrest⟩ := hinv.2.2.2.2.2.2.2.1 hrc
  have hrUd : st.r ∈ st.Ud := by
    rw [hinv.2.2.2.2.2.1, Finset.mem_filter]; exact ⟨Finset.mem_univ _, fun _ _ => rfl⟩
  obtain ⟨⟨α0, hα0Q, hα0U, hr_not⟩, ⟨α1, hα1Q, hα1U, hr_in⟩⟩ := claim_datainout hinv hQs hrUd
  have hcnt_mk : ∀ (α : K3String n) (d : Cslib.BitString n → K3), (∀ s, d s ≠ .unknown) →
      unknownCount (mkMuxV α d) = unknownCount α := fun α d hd => by
    symm
    refine Finset.card_bij (fun i _ => muxIdxEquiv n (Sum.inl i)) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [mkMuxV, (Finset.mem_filter.mp hi).2]⟩
    · intro i1 _ i2 _ heq
      exact Sum.inl.inj ((muxIdxEquiv n).injective heq)
    · intro j hj
      have hju := (Finset.mem_filter.mp hj).2
      cases hsym : (muxIdxEquiv n).symm j with
      | inl i =>
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [mkMuxV, hsym] using hju⟩, ?_⟩
        rw [← hsym, Equiv.apply_symm_apply]
      | inr s => simp only [mkMuxV, hsym] at hju; exact absurd hju (hd s)
  let d : Cslib.BitString n → K3 := fun s => if s = st.r then .false else .true
  let z0 := mkMuxV α0 d
  let z1 := mkMuxV α1 d
  have hz0 : st.Consistent z0 := ⟨fun i hi => by simp [z0, muxSelV, mkMuxV, hα0Q i hi],
    fun s hs => by
      by_cases hsr : s = st.r
      · subst hsr; simp [z0, muxDataV, mkMuxV, d, hdr]
      · simp [z0, muxDataV, mkMuxV, d, hsr, hrest s hs hsr]⟩
  have hz1 : st.Consistent z1 := ⟨fun i hi => by simp [z1, muxSelV, mkMuxV, hα1Q i hi],
    fun s hs => by
      by_cases hsr : s = st.r
      · subst hsr; simp [z1, muxDataV, mkMuxV, d, hdr]
      · simp [z1, muxDataV, mkMuxV, d, hsr, hrest s hs hsr]⟩
  have hv0 : hazardFreeExt (muxFun n) z0 = .true := by
    rw [hazardFreeExt_muxFun_eq]
    have hall1 : ∀ s ∈ resolutions α0, d s = .true := fun s hs => by
      have hne : s ≠ st.r := fun h => hr_not (h ▸ hs)
      simp [d, hne]
    have hnot0 : ¬ ∀ s ∈ resolutions α0, d s = .false := by
      obtain ⟨s0, hs0⟩ := resolutions_nonempty α0
      intro h; have := h s0 hs0; rw [hall1 s0 hs0] at this; cases this
    split_ifs; rfl
  have hv1 : hazardFreeExt (muxFun n) z1 ≠ .true := by
    rw [hazardFreeExt_muxFun_eq]
    have hnot1 : ¬ ∀ s ∈ resolutions α1, d s = .true := fun h => by
      have := h st.r hr_in; simp [d] at this
    split_ifs <;> decide
  have h0 := hleaf z0 hz0
    (by rw [hcnt_mk _ _ (fun s => by simp only [d]; split_ifs <;> decide)]; exact hα0U)
  have h1 := hleaf z1 hz1
    (by rw [hcnt_mk _ _ (fun s => by simp only [d]; split_ifs <;> decide)]; exact hα1U)
  exact hv1 (h1.trans (h0.symm.trans hv0))

/-- **Unified lower bound (completing the proof of Theorem 4.5)**:
At any leaf consistent with `st` (with `k ≤ n`), `|Q_s| + |Q_d| ≥ 2^k + n`, whether or not
`rChanged` fired! -/
theorem advMux_query_count_ge {n k : ℕ} (hkn : k ≤ n) {st : AdvMuxState n} (hinv : st.Inv k)
    {v : K3}
    (hleaf : ∀ z : K3String (n + 2 ^ n), st.Consistent z → unknownCount z ≤ k →
      hazardFreeExt (muxFun n) z = v) :
    2 ^ k + n ≤ st.Qs.card + st.Qd.card := by
  have hUd_sub : st.Ud ⊆ st.Qd :=
    Finset.sdiff_eq_empty_iff_subset.mp (claim_nounqueriedud hinv hleaf)
  have hUd_card : st.Ud.card = 2 ^ (n - st.Cs.card) := by
    rw [hinv.2.2.2.2.2.1]
    -- Bijection between `{b : BitString n | ∀ i ∈ Cs, b i = r i}` and `((Fin n \ Cs) → Bool)`.
    let U := (Finset.univ : Finset (Fin n)) \ st.Cs
    have hbij : (Finset.univ.filter fun b : Cslib.BitString n => ∀ i ∈ st.Cs, b i = st.r i).card =
        (Finset.univ : Finset (U → Bool)).card := by
      refine Finset.card_bij (fun b _ j => b j.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro b1 hb1 b2 hb2 h
        funext i
        by_cases hi : i ∈ st.Cs
        · exact ((Finset.mem_filter.mp hb1).2 i hi).trans ((Finset.mem_filter.mp hb2).2 i hi).symm
        · exact congrFun h ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩
      · intro g _
        let b : Cslib.BitString n := fun i =>
          if h : i ∈ st.Cs then st.r i else g ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
        refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [b, hi]⟩,
          funext fun ⟨i, hi⟩ => by simp [b, (Finset.mem_sdiff.mp hi).2]⟩
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hQd_ge : 2 ^ (n - st.Cs.card) ≤ st.Qd.card := hUd_card ▸ Finset.card_le_card hUd_sub
  rcases hinv.2.2.2.2.2.2.2.2 hUd_sub with hrc | hCne
  · -- Case 1: `rChanged = true`, so `Qs = univ` by `claim_allsel_of_rChanged`.
    have hQs_u := claim_allsel_of_rChanged hinv hrc hleaf
    have hQs_c : st.Qs.card = n := by rw [hQs_u, Finset.card_univ, Fintype.card_fin]
    have hCs_c : st.Cs.card = n - k := by
      by_cases hQk : st.Qs.card ≤ k
      · have hnk : n = k := by omega
        rw [hinv.2.1 hQk, Finset.card_empty]; omega
      · have := hinv.2.2.1 (by omega); omega
    have hsub : n - st.Cs.card = k := by omega
    rw [hsub] at hQd_ge
    omega
  · -- Case 2: `Cs.Nonempty` (so `k < Qs.card ≤ n`), hence `|Qs| + |Qd| ≥ (n - d) + 2^(k + d)`.
    have hCpos : 0 < st.Cs.card := Finset.card_pos.mpr hCne
    have hQk : k < st.Qs.card := by
      by_contra hle; push Not at hle; rw [hinv.2.1 hle, Finset.card_empty] at hCpos; omega
    have hCk : st.Cs.card + k = st.Qs.card := hinv.2.2.1 hQk
    have hQle : st.Qs.card ≤ n := (Finset.card_le_univ st.Qs).trans_eq (Fintype.card_fin n)
    set d := n - st.Qs.card
    have hsub : n - st.Cs.card = k + d := by omega
    rw [hsub] at hQd_ge
    have hpow : 2 ^ k + d ≤ 2 ^ (k + d) := by
      have h2d : 1 + d ≤ 2 ^ d := by
        clear hQd_ge hsub hQle hCk hQk hCpos hUd_card hUd_sub hinv hkn
        induction d with
        | zero => simp
        | succ m ih =>
          have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
          rw [pow_succ]; omega
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      calc 2 ^ k + d ≤ 2 ^ k + 2 ^ k * d := Nat.add_le_add_left (Nat.le_mul_of_pos_left d h2k) _
        _ = 2 ^ k * (1 + d) := by ring
        _ ≤ 2 ^ k * 2 ^ d := Nat.mul_le_mul_left _ h2d
        _ = 2 ^ (k + d) := (pow_add 2 k d).symm
    omega

end AdvMuxState

/-- **Theorem 4.5 (`thm:muxevasive`) of `arXiv:2507.00148`**:
For every `n` and `k ≤ 2^n + n`, the optimal depth of a ternary decision tree computing `MUX̃_n`
on inputs with at most `k` uncertain bits is `min (2^k + n) (2^n + n)`. -/
theorem thm_muxevasive (n k : ℕ) :
    TernaryTree.uDepthBounded (muxFun n) k = min (2 ^ k + n) (2 ^ n + n) := by
  refine le_antisymm ?_ ?_
  · -- Upper bound: if `k ≤ n`, query all `n` selectors then at most `2^k` active data bits;
    -- if `k > n`, query all `n + 2^n` input variables.
    by_cases hkn : k ≤ n
    · have hmin : min (2 ^ k + n) (2 ^ n + n) = 2 ^ k + n :=
        min_eq_left (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hkn) n)
      rw [hmin]
      let tree : TernaryTree (Fin (n + 2 ^ n)) K3 :=
        TernaryTree.graft
          ((Finset.univ : Finset (Fin n)).toList.map fun i => muxIdxEquiv n (Sum.inl i))
          (fun a =>
            if unknownCount (muxSelV a) ≤ k then
              TernaryTree.queryAll (hazardFreeExt (muxFun n))
                ((resolutions (muxSelV a)).toList.map fun s => muxIdxEquiv n (Sum.inr s)) a
            else .leaf .unknown)
          (fun _ => .unknown)
      have hcomp : tree.ComputesOn (hazardFreeExt (muxFun n)) {z | unknownCount z ≤ k} := by
        intro z hz
        rw [TernaryTree.eval_graft]
        set a' : K3String (n + 2 ^ n) := fun j =>
          if j ∈ (Finset.univ : Finset (Fin n)).toList.map (fun i => muxIdxEquiv n (Sum.inl i))
          then z j else .unknown
        have hsel : muxSelV a' = muxSelV z := by funext i; simp [muxSelV, a']
        have hcnt_le : unknownCount (muxSelV a') ≤ k := by
          rw [hsel]
          have hsub : (Finset.univ.filter fun i : Fin n => muxSelV z i = .unknown).image
                (fun i => muxIdxEquiv n (Sum.inl i)) ⊆
              Finset.univ.filter fun j : Fin (n + 2 ^ n) => z j = .unknown := by
            intro j hj
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _
            (fun _ _ h => Sum.inl.inj ((muxIdxEquiv n).injective h))] at hcard
          exact hcard.trans hz
        simp only [hcnt_le, ↓reduceIte, TernaryTree.eval_queryAll]
        have hz_eq : (fun j => if j ∈ (resolutions (muxSelV a')).toList.map
              (fun s => muxIdxEquiv n (Sum.inr s)) then z j else a' j) =
            mkMuxV (muxSelV z)
              (fun s => if s ∈ resolutions (muxSelV z) then muxDataV z s else .unknown) := by
          funext j
          have heq := (Equiv.apply_symm_apply (muxIdxEquiv n) j).symm
          conv_lhs => rw [heq]
          conv_rhs => rw [heq]
          cases hsym : (muxIdxEquiv n).symm j with
          | inl i => simp [mkMuxV, muxSelV, a']
          | inr s =>
            rw [hsel]
            simp only [mkMuxV, muxDataV, a', Equiv.symm_apply_apply, List.mem_map,
              Finset.mem_toList, Finset.mem_univ, true_and]
            have hnot_inl : ¬ ∃ i : Fin n, muxIdxEquiv n (Sum.inl i) = muxIdxEquiv n (Sum.inr s) :=
              fun ⟨_, h⟩ => by cases (muxIdxEquiv n).injective h
            simp only [hnot_inl, ↓reduceIte]
            split_ifs with h1 h2 h3
            · rfl
            · exfalso; exact h2 (by obtain ⟨s', hs', he⟩ := h1; exact (Sum.inr.inj
                ((muxIdxEquiv n).injective he)) ▸ hs')
            · exfalso; exact h1 ⟨s, h3, rfl⟩
            · rfl
        rw [hz_eq, hazardFreeExt_muxFun_eq]
        have hz_orig : z = mkMuxV (muxSelV z) (muxDataV z) := by
          funext j
          have heq := (Equiv.apply_symm_apply (muxIdxEquiv n) j).symm
          conv_lhs => rw [heq]
          cases hsym : (muxIdxEquiv n).symm j with
          | inl i => simp [mkMuxV, muxSelV, hsym]
          | inr s => simp [mkMuxV, muxDataV, hsym]
        conv_rhs => rw [hz_orig]
        rw [hazardFreeExt_muxFun_eq]
        have hiff0 : (∀ s ∈ resolutions (muxSelV z),
            (if s ∈ resolutions (muxSelV z) then muxDataV z s else .unknown) = .false) ↔
            ∀ s ∈ resolutions (muxSelV z), muxDataV z s = .false := by
          constructor <;> intro h s hs <;> simpa [hs] using h s hs
        have hiff1 : (∀ s ∈ resolutions (muxSelV z),
            (if s ∈ resolutions (muxSelV z) then muxDataV z s else .unknown) = .true) ↔
            ∀ s ∈ resolutions (muxSelV z), muxDataV z s = .true := by
          constructor <;> intro h s hs <;> simpa [hs] using h s hs
        simp [hiff0, hiff1]
      have hdepth : tree.depth ≤ 2 ^ k + n := by
        have h1 := TernaryTree.depth_graft_le
          ((Finset.univ : Finset (Fin n)).toList.map fun i => muxIdxEquiv n (Sum.inl i))
          (fun a =>
            if unknownCount (muxSelV a) ≤ k then
              TernaryTree.queryAll (hazardFreeExt (muxFun n))
                ((resolutions (muxSelV a)).toList.map fun s => muxIdxEquiv n (Sum.inr s)) a
            else .leaf .unknown)
          (fun _ => .unknown) (d := 2 ^ k) (fun a => by
            split_ifs with ha
            · refine (TernaryTree.depth_queryAll_le _ _ _).trans ?_
              rw [List.length_map, Finset.length_toList]
              have hres_card : (resolutions (muxSelV a)).card = 2 ^ unknownCount (muxSelV a) := by
                let U := Finset.univ.filter fun i : Fin n => muxSelV a i = .unknown
                have hbij : (resolutions (muxSelV a)).card = (Finset.univ : Finset (U →
                  Bool)).card := by
                  refine Finset.card_bij (fun y _ i => y i.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
                  · intro y1 hy1 y2 hy2 h; funext i
                    cases hαi : muxSelV a i with
                    | unknown => exact congrFun h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      hαi⟩⟩
                    | false =>
                      exact (mem_resolutions_iff.mp hy1 i false hαi).trans
                        (mem_resolutions_iff.mp hy2 i false hαi).symm
                    | true =>
                      exact (mem_resolutions_iff.mp hy1 i true hαi).trans
                        (mem_resolutions_iff.mp hy2 i true hαi).symm
                  · intro g _
                    let y : Cslib.BitString n := fun i =>
                      if h : i ∈ U then g ⟨i, h⟩ else (muxSelV a i).toOption.getD false
                    refine ⟨y, mem_resolutions_iff.mpr fun i b hb => ?_, funext fun ⟨i,
                      hi⟩ => by simp [y, hi]⟩
                    have hnot : i ∉ U := by simp [U, hb]
                    cases b <;> simp [y, hnot, hb]
                rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                  Fintype.card_coe]; rfl
              rw [hres_card]
              exact Nat.pow_le_pow_right (by decide) ha
            · simp)
        rw [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_fin] at h1
        exact h1.trans_eq (Nat.add_comm n (2 ^ k))
      exact (TernaryTree.uDepthBounded_le_depth hcomp).trans hdepth
    · have hmin : min (2 ^ k + n) (2 ^ n + n) = 2 ^ n + n :=
        min_eq_right (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (by omega)) n)
      rw [hmin]
      obtain ⟨t, ht, htd⟩ := TernaryTree.exists_computes (hazardFreeExt (muxFun n))
      rw [Fintype.card_fin] at htd
      exact (TernaryTree.uDepthBounded_le_depth (fun z _ => ht z)).trans (by omega)
  · -- Lower bound: walk any tree computing `MUX̃_n` on `{z | unknownCount z ≤ k'}` against
    -- Algorithm 2 with `k' := min k n`!
    set k' := min k n
    have hk'n : k' ≤ n := min_le_right k n
    have hk'k : k' ≤ k := min_le_left k n
    have hmin_eq : min (2 ^ k + n) (2 ^ n + n) = 2 ^ k' + n := by
      dsimp only [k']
      by_cases hkn : k ≤ n
      · rw [min_eq_left hkn,
        min_eq_left (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hkn) n)]
      · have hnk : n ≤ k := by omega
        rw [min_eq_right hnk,
          min_eq_right (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hnk) n)]
    rw [hmin_eq]
    obtain ⟨t, ht, htd⟩ := TernaryTree.exists_computesOn_depth_eq_uDepthBounded (muxFun n) k
    rw [← htd]
    -- Walk `t` against `AdvMuxState.step k'`, proving `2^k' + n - (Qs.card + Qd.card) ≤ s.depth`.
    have hwalk : ∀ (s : TernaryTree (Fin (n + 2 ^ n)) K3) (st : AdvMuxState n),
        st.Inv k' →
        (∀ z : K3String (n + 2 ^ n), st.Consistent z → unknownCount z ≤ k' →
          s.eval z = hazardFreeExt (muxFun n) z) →
        (2 ^ k' + n) - (st.Qs.card + st.Qd.card) ≤ s.depth := by
      intro s
      induction s with
      | leaf v =>
        intro st hinv hs
        have hge := AdvMuxState.advMux_query_count_ge hk'n hinv
          fun z hcon hcnt => (hs z hcon hcnt).symm
        simp only [TernaryTree.depth_leaf]; omega
      | node q s0 su s1 ih0 ihu ih1 =>
        intro st hinv hs
        let st' := (st.step k' q).1
        let ans := (st.step k' q).2
        have hinv' : st'.Inv k' := AdvMuxState.inv_step k' hinv q
        have hcard_le : st'.Qs.card + st'.Qd.card ≤ st.Qs.card + st.Qd.card + 1 := by
          dsimp only [st', AdvMuxState.step]
          cases hsym : (muxIdxEquiv n).symm q with
          | inl i =>
            simp only
            by_cases hi : i ∈ st.Qs
            · simp [hi]
            · simp only [hi, ↓reduceIte]
              split_ifs <;> simp [Finset.card_insert_of_notMem hi] <;> omega
          | inr r =>
            simp only
            by_cases hr : r ∈ st.Qd
            · simp [hr]
            · simp only [hr, ↓reduceIte]
              split_ifs <;> simp [Finset.card_insert_of_notMem hr] <;> omega
        have hcon_step : ∀ z : K3String (n + 2 ^ n), st'.Consistent z →
            st.Consistent z ∧ z q = ans := by
          intro z hcon'
          dsimp only [st', ans, AdvMuxState.step] at hcon' ⊢
          cases hsym : (muxIdxEquiv n).symm q with
          | inl i =>
            have hqi : q = muxIdxEquiv n (Sum.inl i) := by rw [← hsym, Equiv.apply_symm_apply]
            by_cases hi : i ∈ st.Qs
            · simp only [hsym, hi, ↓reduceIte] at hcon' ⊢
              exact ⟨hcon', by rw [hqi]; exact hcon'.1 i hi⟩
            · simp only [hsym, hi, ↓reduceIte] at hcon' ⊢
              by_cases hle : (insert i st.Qs).card ≤ k'
              · simp only [hle, ↓reduceIte] at hcon' ⊢
                refine ⟨⟨fun j hj => ?_, hcon'.2⟩, ?_⟩
                · have hji : j ≠ i := fun h => hi (h ▸ hj)
                  simpa [hji] using hcon'.1 j (Finset.mem_insert_of_mem hj)
                · rw [hqi]
                  have hi' := hcon'.1 i (Finset.mem_insert_self _ _)
                  simpa [muxSelV] using hi'
              · simp only [hle, ↓reduceIte] at hcon' ⊢
                refine ⟨⟨fun j hj => ?_, hcon'.2⟩, ?_⟩
                · have hji : j ≠ i := fun h => hi (h ▸ hj)
                  simpa [hji] using hcon'.1 j (Finset.mem_insert_of_mem hj)
                · rw [hqi]
                  have hi' := hcon'.1 i (Finset.mem_insert_self _ _)
                  simpa [muxSelV] using hi'
          | inr r =>
            have hqr : q = muxIdxEquiv n (Sum.inr r) := by rw [← hsym, Equiv.apply_symm_apply]
            by_cases hr : r ∈ st.Qd
            · simp only [hsym, hr, ↓reduceIte] at hcon' ⊢
              exact ⟨hcon', by rw [hqr]; exact hcon'.2 r hr⟩
            · simp only [hsym, hr, ↓reduceIte] at hcon' ⊢
              by_cases hsing : st.Ud \ st.Qd = {r}
              · simp only [hsing, ↓reduceIte] at hcon' ⊢
                refine ⟨⟨hcon'.1, fun j hj => ?_⟩, ?_⟩
                · have hjr : j ≠ r := fun h => hr (h ▸ hj)
                  simpa [hjr] using hcon'.2 j (Finset.mem_insert_of_mem hj)
                · rw [hqr]
                  have hr' := hcon'.2 r (Finset.mem_insert_self _ _)
                  simpa [muxDataV] using hr'
              · simp only [hsing, ↓reduceIte] at hcon' ⊢
                refine ⟨⟨hcon'.1, fun j hj => ?_⟩, ?_⟩
                · have hjr : j ≠ r := fun h => hr (h ▸ hj)
                  simpa [hjr] using hcon'.2 j (Finset.mem_insert_of_mem hj)
                · rw [hqr]
                  have hr' := hcon'.2 r (Finset.mem_insert_self _ _)
                  simpa [muxDataV] using hr'
        simp only [TernaryTree.depth_node]
        cases hans : ans with
        | false =>
          have h0 := ih0 st' hinv' fun z hcon' hcnt => by
            obtain ⟨hcon, hzq⟩ := hcon_step z hcon'
            simpa [TernaryTree.eval_leaf, TernaryTree.eval_node, hzq, hans] using hs z hcon hcnt
          omega
        | unknown =>
          have hu := ihu st' hinv' fun z hcon' hcnt => by
            obtain ⟨hcon, hzq⟩ := hcon_step z hcon'
            simpa [TernaryTree.eval_leaf, TernaryTree.eval_node, hzq, hans] using hs z hcon hcnt
          omega
        | true =>
          have h1 := ih1 st' hinv' fun z hcon' hcnt => by
            obtain ⟨hcon, hzq⟩ := hcon_step z hcon'
            simpa [TernaryTree.eval_leaf, TernaryTree.eval_node, hzq, hans] using hs z hcon hcnt
          omega
    have h0 := hwalk t (AdvMuxState.init n) (AdvMuxState.inv_init n k')
      (fun z _ hcnt => ht z (hcnt.trans hk'k))
    simpa [AdvMuxState.init] using h0

/-- **Theorem 1.3 (`thm:muxdepth`) of `arXiv:2507.00148`**: `D_u(MUX_n) = 2^n + n`. -/
theorem thm_muxdepth (n : ℕ) : TernaryTree.uDepth (muxFun n) = 2 ^ n + n := by
  have h1 : TernaryTree.uDepth (muxFun n) = TernaryTree.uDepthBounded (muxFun n) (n + 2 ^ n) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨t, ht, htd⟩ :=
        TernaryTree.exists_computesOn_depth_eq_uDepthBounded (muxFun n) (n + 2 ^ n)
      exact (TernaryTree.uDepth_le_depth (fun x => ht x
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _)))).trans_eq htd
    · obtain ⟨t, ht, htd⟩ := TernaryTree.exists_computes_depth_eq_uDepth (muxFun n)
      exact (TernaryTree.uDepthBounded_le_depth (fun x _ => ht x)).trans_eq htd
  rw [h1, thm_muxevasive n (n + 2 ^ n)]
  have hle : n ≤ n + 2 ^ n := Nat.le_add_right _ _
  exact min_eq_right (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hle) n)


end Papers.arxiv_2507_00148

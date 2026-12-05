module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Chalupa, Thomas A. Henzinger, Nicolas
   Mazzocchi, N. Ege Saraç, "Automating the Analysis of Quantitative Automata with QuAK",
   arXiv:2501.16088, https://arxiv.org/abs/2501.16088. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.OmegaRegularLanguage
public import Papers.arxiv_2501_16088.SafetyClosure
import Cslib.Computability.Automata.NA.Basic
import Mathlib.Tactic

/-!
# Büchi Automaton Reductions and Ultimately Periodic Witnesses

This module connects the threshold $\omega$-languages of basic quantitative automata
(`Inf`, `Sup`, `LimInf`, `LimSup`) to `Cslib.Automata.NA.Buchi` and
`Cslib.ωLanguage.IsRegular`. Using Cslib's Büchi complementation
(`Cslib.ωLanguage.IsRegular.compl`), intersection (`Cslib.ωLanguage.IsRegular.inf`), and
$\omega$-regular decomposition (`Cslib.ωLanguage.IsRegular.eq_fin_iSup_hmul_omegaPow`), it proves
that every negative instance of inclusion, universality, or equivalence for basic quantitative
automata admits an ultimately periodic counterexample witness (`main.tex:228,247-248,544-547`).

## Main definitions

* `QuantAutomaton.reindex`: transport of a quantitative automaton along equivalences of alphabets
  and state spaces.
* `thresholdLang`: the $\omega$-language $\{ w \in \Sigma^\omega \mid v \le \mathcal{A}_f(w) \}$.

## Main results

* `exists_ultimatelyPeriodic_of_isRegular_nonempty`: every nonempty $\omega$-regular language in
  `Cslib.ωLanguage` contains an ultimately periodic word.
* `val_attained_basic`: for `Inf`, `Sup`, `LimInf`, and `LimSup`, `A.val f w` is attained by a
  concrete run and lies in `A.weightSet`.
* `thresholdLang_isRegular_basic`: the threshold $\omega$-languages of `Inf`, `Sup`, `LimInf`,
  and `LimSup` automata are $\omega$-regular via explicit `Cslib.Automata.NA.Buchi` constructions.
* `exists_ultimatelyPeriodic_inclusion_witness_basic`,
  `exists_ultimatelyPeriodic_not_universal_basic`, and
  `exists_ultimatelyPeriodic_not_equiv_basic`: ultimately periodic counterexample witnesses for
  non-inclusion, non-universality, and non-equivalence of basic quantitative automata.
-/

public section

namespace Papers.arxiv_2501_16088

open Cslib Cslib.Automata Cslib.ωSequence Filter

variable {Sym Sym' Q Q' : Type*}

section ReindexAndRegular

/-- Transport a quantitative automaton along equivalences of alphabet and state space. -/
noncomputable def QuantAutomaton.reindex (A : QuantAutomaton Sym Q) (eSym : Sym ≃ Sym')
    (eQ : Q ≃ Q') : QuantAutomaton Sym' Q' where
  init := eQ A.init
  trans q' a' := by
    classical
    exact (A.trans (eQ.symm q') (eSym.symm a')).image fun p ↦ (p.1, eQ p.2)
  total q' a' := by
    classical
    obtain ⟨p, hp⟩ := A.total (eQ.symm q') (eSym.symm a')
    exact ⟨(p.1, eQ p.2), Finset.mem_image.2 ⟨p, hp, rfl⟩⟩

/-- Initial state of `A.reindex eSym eQ`. -/
@[simp]
theorem QuantAutomaton.reindex_init (A : QuantAutomaton Sym Q) (eSym : Sym ≃ Sym') (eQ : Q ≃ Q') :
    (A.reindex eSym eQ).init = eQ A.init := by
  unfold QuantAutomaton.reindex; rfl

/-- Transition membership of `A.reindex eSym eQ`. -/
theorem QuantAutomaton.mem_reindex_trans (A : QuantAutomaton Sym Q) (eSym : Sym ≃ Sym')
    (eQ : Q ≃ Q') (q' : Q') (a' : Sym') (x : ℚ) (r' : Q') :
    (x, r') ∈ (A.reindex eSym eQ).trans q' a' ↔
      (x, eQ.symm r') ∈ A.trans (eQ.symm q') (eSym.symm a') := by
  classical
  unfold QuantAutomaton.reindex
  simp only [Finset.mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨y, q, htr, rfl, rfl⟩
    simpa using htr
  · intro htr
    exact ⟨x, eQ.symm r', htr, rfl, eQ.apply_symm_apply r'⟩

/-- `A.reindex eSym eQ` assigns the exact same value to `w.map eSym` as `A` assigns to `w`. -/
theorem QuantAutomaton.reindex_val (A : QuantAutomaton Sym Q) (eSym : Sym ≃ Sym') (eQ : Q ≃ Q')
    (f : ωSequence ℚ → ℝ) (w : ωSequence Sym) :
    (A.reindex eSym eQ).val f (w.map eSym) = A.val f w := by
  have h1 : ∀ ρ : Run A w, ∃ ρ' : Run (A.reindex eSym eQ) (w.map eSym), ρ'.weights = ρ.weights :=
    fun ρ ↦
    ⟨⟨ρ.states.map eQ, ρ.weights, by
        change eQ (ρ.states 0) = (A.reindex eSym eQ).init
        rw [ρ.init_eq, A.reindex_init],
      fun i ↦ by
        change (ρ.weights i, eQ (ρ.states (i + 1))) ∈
          (A.reindex eSym eQ).trans (eQ (ρ.states i)) (eSym (w i))
        rw [A.mem_reindex_trans, eQ.symm_apply_apply, eQ.symm_apply_apply, eSym.symm_apply_apply]
        exact ρ.step i⟩, rfl⟩
  have h2 : ∀ ρ' : Run (A.reindex eSym eQ) (w.map eSym), ∃ ρ : Run A w, ρ.weights = ρ'.weights :=
    fun ρ' ↦
    ⟨⟨ρ'.states.map eQ.symm, ρ'.weights, by
        change eQ.symm (ρ'.states 0) = A.init
        rw [ρ'.init_eq, A.reindex_init, eQ.symm_apply_apply],
      fun i ↦ by
        have hst := ρ'.step i
        rw [A.mem_reindex_trans] at hst
        change (ρ'.weights i, eQ.symm (ρ'.states (i + 1))) ∈
          A.trans (eQ.symm (ρ'.states i)) (eSym.symm (eSym (w i))) at hst
        rwa [eSym.symm_apply_apply] at hst⟩, rfl⟩
  rw [QuantAutomaton.val_eq_sSup, QuantAutomaton.val_eq_sSup]
  congr 1
  ext y
  constructor
  · rintro ⟨ρ', rfl⟩
    obtain ⟨ρ, hρ⟩ := h2 ρ'
    exact ⟨ρ, hρ.symm ▸ rfl⟩
  · rintro ⟨ρ, rfl⟩
    obtain ⟨ρ', hρ'⟩ := h1 ρ
    exact ⟨ρ', hρ' ▸ rfl⟩

/-- Mapping an ultimately periodic word by any function preserves ultimate periodicity. -/
theorem isUltimatelyPeriodic_map {g : Sym → Sym'} {w : ωSequence Sym}
    (hw : IsUltimatelyPeriodic w) : IsUltimatelyPeriodic (w.map g) := by
  rw [isUltimatelyPeriodic_iff] at hw ⊢
  rcases hw with ⟨u, v, hv, rfl⟩
  have hgv : v.map g ≠ [] := by simpa using hv
  refine ⟨u.map g, v.map g, hgv, DFunLike.ext _ _ fun k ↦ ?_⟩
  change g ((u ++ω periodicWord v hv) k) = (u.map g ++ω periodicWord (v.map g) hgv) k
  by_cases hk : k < u.length
  · rw [appendωSequence_get_lt u _ hk,
      appendωSequence_get_lt (u.map g) _ (by simp [hk]), List.getElem_map]
  · push Not at hk
    rw [appendωSequence_get_ge u _ hk,
      appendωSequence_get_ge (u.map g) _ (by simp [hk]),
      periodicWord_apply, periodicWord_apply]
    simp only [List.length_map, List.getElem_map]

/-- Every nonempty $\omega$-regular language in `Cslib.ωLanguage` contains an ultimately periodic
word. -/
theorem exists_ultimatelyPeriodic_of_isRegular_nonempty {Symbol : Type} [Inhabited Symbol]
    {p : ωLanguage Symbol} (hp : p.IsRegular) (hne : ∃ w, w ∈ p) :
    ∃ w : ωSequence Symbol, IsUltimatelyPeriodic w ∧ w ∈ p := by
  obtain ⟨n, l, m, _, hp_eq⟩ := (ωLanguage.IsRegular.eq_fin_iSup_hmul_omegaPow p).1 hp
  rcases hne with ⟨w0, hw0⟩
  rw [hp_eq, ωLanguage.mem_iSup] at hw0
  rcases hw0 with ⟨i, hi⟩
  rw [ωLanguage.mem_hmul] at hi
  rcases hi with ⟨u, hu, t, ht, _⟩
  rw [ωLanguage.mem_omegaPow] at ht
  rcases ht with ⟨xs, _, hxs⟩
  let v : List Symbol := xs 0
  have hv_mem : v ∈ m i - 1 := hxs 0
  have hv_ne : v ≠ [] := by
    have h1 := (Language.mem_sub_one (l := m i) (x := v)).1 hv_mem
    exact h1.2
  have hv_pos : 0 < v.length := List.length_pos_iff.2 hv_ne
  let ls : ωSequence (List Symbol) := ωSequence.const v
  have hcum : ∀ k : ℕ, ls.cumLen k = k * v.length := fun k ↦ by
    induction k with
    | zero => rw [ωSequence.cumLen_zero, Nat.zero_mul]
    | succ k ih =>
      rw [ωSequence.cumLen_succ, ih, Nat.succ_mul]
      rfl
  have hflat_eq : ls.flatten = periodicWord v hv_ne := by
    refine DFunLike.ext _ _ fun k ↦ ?_
    have hdiv : k = ls.cumLen (k / v.length) + k % v.length := by
      rw [hcum, Nat.mul_comm]
      exact (Nat.div_add_mod k v.length).symm
    conv_lhs => rw [hdiv]
    have hfl := ωSequence.flatten_get_add ls (n := k / v.length) (k := k % v.length)
      (Nat.mod_lt k hv_pos) (fun _ ↦ hv_pos)
    rw [hfl, periodicWord_apply]
    rfl
  have hper_mem : periodicWord v hv_ne ∈ (m i)^ω := by
    rw [← hflat_eq]
    exact ωLanguage.flatten_mem_omegaPow (fun _ ↦ hv_mem)
  refine ⟨u ++ω periodicWord v hv_ne, ?_, ?_⟩
  · exact (isUltimatelyPeriodic_iff _).2 ⟨u, v, hv_ne, rfl⟩
  · rw [hp_eq, ωLanguage.mem_iSup]
    exact ⟨i, ωLanguage.append_mem_hmul hu hper_mem⟩

end ReindexAndRegular

section BasicAttainmentAndBuchi

/-- For `Inf`, `Sup`, `LimInf`, and `LimSup`, the value `A.val f w` is attained by a concrete run
and belongs to `A.weightSet`. -/
theorem val_attained_basic [Fintype Sym] [Fintype Q] (A : QuantAutomaton Sym Q)
    (w : ωSequence Sym) :
    (∃ ρ : Run A w, valInf ρ.weights = A.val valInf w ∧
      ∃ r ∈ A.weightSet, valInf ρ.weights = (r : ℝ)) ∧
    (∃ ρ : Run A w, valSup ρ.weights = A.val valSup w ∧
      ∃ r ∈ A.weightSet, valSup ρ.weights = (r : ℝ)) ∧
    (∃ ρ : Run A w, valLimInf ρ.weights = A.val valLimInf w ∧
      ∃ r ∈ A.weightSet, valLimInf ρ.weights = (r : ℝ)) ∧
    (∃ ρ : Run A w, valLimSup ρ.weights = A.val valLimSup w ∧
      ∃ r ∈ A.weightSet, valLimSup ρ.weights = (r : ℝ)) := by
  have hrun_wt : ∀ (ρ : Run A w) (k : ℕ), ρ.weights k ∈ A.weightSet :=
    fun ρ k ↦ A.mem_weightSet_of_trans (ρ.step k)
  have hfin_img : ((A.weightSet : Set ℚ).image ((↑) : ℚ → ℝ)).Finite :=
    (A.weightSet.finite_toSet).image _
  have haux : ∀ (f : ωSequence ℚ → ℝ),
      (∀ ρ : Run A w, ∃ r ∈ A.weightSet, f ρ.weights = (r : ℝ)) →
      ∃ ρ : Run A w, f ρ.weights = A.val f w ∧ ∃ r ∈ A.weightSet, f ρ.weights = (r : ℝ) := by
    intro f hf
    let S : Set ℝ := { y : ℝ | ∃ ρ : Run A w, y = f ρ.weights }
    have hSne : S.Nonempty := by
      obtain ⟨ρ⟩ := A.nonempty_run w
      exact ⟨f ρ.weights, ρ, rfl⟩
    have hSsub : S ⊆ ((A.weightSet : Set ℚ).image ((↑) : ℚ → ℝ)) := by
      rintro y ⟨ρ, rfl⟩
      obtain ⟨r, hr, hreq⟩ := hf ρ
      exact ⟨r, hr, hreq.symm⟩
    have hSfin : S.Finite := hfin_img.subset hSsub
    have hmem : sSup S ∈ S := hSfin.isClosed.csSup_mem hSne hSfin.bddAbove
    rcases hmem with ⟨ρ, hρ⟩
    rw [← QuantAutomaton.val_eq_sSup] at hρ
    exact ⟨ρ, hρ.symm, hf ρ⟩
  refine ⟨haux valInf fun ρ ↦ valInf_mem_finset (hrun_wt ρ),
    haux valSup fun ρ ↦ valSup_mem_finset (hrun_wt ρ),
    haux valLimInf fun ρ ↦ ?_,
    haux valLimSup fun ρ ↦ ?_⟩
  · obtain ⟨r, hr, hreq, _, _⟩ := valLimInf_mem_finset (hrun_wt ρ)
    exact ⟨r, hr, hreq⟩
  · obtain ⟨r, hr, hreq, _, _⟩ := valLimSup_mem_finset (hrun_wt ρ)
    exact ⟨r, hr, hreq⟩

/-- Threshold $\omega$-language `{ w | (v : ℝ) ≤ A.val f w }` of a quantitative automaton. -/
def thresholdLang (A : QuantAutomaton Sym Q) (f : ωSequence ℚ → ℝ) (v : ℚ) : ωLanguage Sym :=
  ωLanguage.ofSet { w : ωSequence Sym | (v : ℝ) ≤ A.val f w }

/-- Membership characterization for `thresholdLang`. -/
@[simp]
theorem mem_thresholdLang (A : QuantAutomaton Sym Q) (f : ωSequence ℚ → ℝ) (v : ℚ)
    (w : ωSequence Sym) : w ∈ thresholdLang A f v ↔ (v : ℝ) ≤ A.val f w := by
  unfold thresholdLang
  exact Iff.rfl

/-- For any basic value function `f ∈ {valInf, valSup, valLimInf, valLimSup}`, `(v : ℝ) ≤ A.val f w`
holds iff there exists a run `ρ` of `A` on `w` with `(v : ℝ) ≤ f ρ.weights`. -/
theorem le_val_iff_exists_run_basic [Finite Sym] [Finite Q] (A : QuantAutomaton Sym Q)
    (w : ωSequence Sym) (v : ℚ) :
    ((v : ℝ) ≤ A.val valInf w ↔ ∃ ρ : Run A w, (v : ℝ) ≤ valInf ρ.weights) ∧
    ((v : ℝ) ≤ A.val valSup w ↔ ∃ ρ : Run A w, (v : ℝ) ≤ valSup ρ.weights) ∧
    ((v : ℝ) ≤ A.val valLimInf w ↔ ∃ ρ : Run A w, (v : ℝ) ≤ valLimInf ρ.weights) ∧
    ((v : ℝ) ≤ A.val valLimSup w ↔ ∃ ρ : Run A w, (v : ℝ) ≤ valLimSup ρ.weights) := by
  let _ : Fintype Sym := Fintype.ofFinite Sym
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Nonempty Sym := ⟨w 0⟩
  obtain ⟨⟨ρ1, h1, _⟩, ⟨ρ2, h2, _⟩, ⟨ρ3, h3, _⟩, ⟨ρ4, h4, _⟩⟩ := val_attained_basic A w
  have hb := valBoundedOn_six A
  refine ⟨⟨fun h ↦ ⟨ρ1, h1.symm ▸ h⟩, fun ⟨ρ, hρ⟩ ↦ le_trans hρ (A.le_val_of_run hb.1 ρ)⟩,
    ⟨fun h ↦ ⟨ρ2, h2.symm ▸ h⟩, fun ⟨ρ, hρ⟩ ↦ le_trans hρ (A.le_val_of_run hb.2.1 ρ)⟩,
    ⟨fun h ↦ ⟨ρ3, h3.symm ▸ h⟩, fun ⟨ρ, hρ⟩ ↦ le_trans hρ (A.le_val_of_run hb.2.2.1 ρ)⟩,
    ⟨fun h ↦ ⟨ρ4, h4.symm ▸ h⟩, fun ⟨ρ, hρ⟩ ↦ le_trans hρ (A.le_val_of_run hb.2.2.2.1 ρ)⟩⟩

private theorem run_le_valInf_iff [Finite Sym] [Finite Q] (A : QuantAutomaton Sym Q)
    {w : ωSequence Sym} (ρ : Run A w) (v : ℚ) :
    (v : ℝ) ≤ valInf ρ.weights ↔ ∀ k, v ≤ ρ.weights k := by
  let _ : Fintype Sym := Fintype.ofFinite Sym
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Nonempty Sym := ⟨w 0⟩
  constructor
  · intro h k
    exact_mod_cast le_trans h (valInf_le_get (fun n ↦ (ρ.weight_bounds n).1) k)
  · intro h
    exact le_valInf fun k ↦ by exact_mod_cast h k

private theorem run_le_valSup_iff [Finite Sym] [Finite Q] (A : QuantAutomaton Sym Q)
    {w : ωSequence Sym} (ρ : Run A w) (v : ℚ) :
    (v : ℝ) ≤ valSup ρ.weights ↔ ∃ k, v ≤ ρ.weights k := by
  let _ : Fintype Sym := Fintype.ofFinite Sym
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Nonempty Sym := ⟨w 0⟩
  constructor
  · intro h
    obtain ⟨r, _, hreq⟩ := valSup_mem_finset (fun k ↦ A.mem_weightSet_of_trans (ρ.step k))
    have hle : (v : ℝ) ≤ (r : ℝ) := hreq ▸ h
    by_contra hnone
    push Not at hnone
    let T : Finset ℚ := A.weightSet.filter fun x ↦ x < v
    have hmem : ∀ k, ρ.weights k ∈ T := fun k ↦
      Finset.mem_filter.2 ⟨A.mem_weightSet_of_trans (ρ.step k), hnone k⟩
    have hTne : T.Nonempty := ⟨ρ.weights 0, hmem 0⟩
    let M : ℚ := T.max' hTne
    have hMlt : M < v := (Finset.mem_filter.1 (Finset.max'_mem T hTne)).2
    have hval_le : valSup ρ.weights ≤ (M : ℝ) :=
      valSup_le fun k ↦ by exact_mod_cast Finset.le_max' T _ (hmem k)
    have hlt : (M : ℝ) < (v : ℝ) := by exact_mod_cast hMlt
    linarith
  · rintro ⟨k, hk⟩
    exact le_trans (by exact_mod_cast hk) (get_le_valSup (fun n ↦ (ρ.weight_bounds n).2) k)

private theorem run_le_valLimInf_iff [Finite Sym] [Finite Q] (A : QuantAutomaton Sym Q)
    {w : ωSequence Sym} (ρ : Run A w) (v : ℚ) :
    (v : ℝ) ≤ valLimInf ρ.weights ↔ ∃ N, ∀ k ≥ N, v ≤ ρ.weights k := by
  let _ : Fintype Sym := Fintype.ofFinite Sym
  let _ : Fintype Q := Fintype.ofFinite Q
  obtain ⟨r, _, hreq, hfreq, hev⟩ :=
    valLimInf_mem_finset (fun k ↦ A.mem_weightSet_of_trans (ρ.step k))
  constructor
  · intro h
    have hvr : v ≤ r := by exact_mod_cast (hreq ▸ h : (v : ℝ) ≤ (r : ℝ))
    rcases eventually_atTop.1 hev with ⟨N, hN⟩
    exact ⟨N, fun k hk ↦ le_trans hvr (hN k hk)⟩
  · rintro ⟨N, hN⟩
    rcases (frequently_atTop.1 hfreq) N with ⟨k, hk, hkr⟩
    have hvr : v ≤ r := hkr ▸ hN k hk
    rw [hreq]
    exact_mod_cast hvr

private theorem run_le_valLimSup_iff [Finite Sym] [Finite Q] (A : QuantAutomaton Sym Q)
    {w : ωSequence Sym} (ρ : Run A w) (v : ℚ) :
    (v : ℝ) ≤ valLimSup ρ.weights ↔ ∃ᶠ k in atTop, v ≤ ρ.weights k := by
  let _ : Fintype Sym := Fintype.ofFinite Sym
  let _ : Fintype Q := Fintype.ofFinite Q
  obtain ⟨r, _, hreq, hfreq, hev⟩ :=
    valLimSup_mem_finset (fun k ↦ A.mem_weightSet_of_trans (ρ.step k))
  constructor
  · intro h
    have hvr : v ≤ r := by exact_mod_cast (hreq ▸ h : (v : ℝ) ≤ (r : ℝ))
    exact hfreq.mono fun k hk ↦ hk ▸ hvr
  · intro hf
    rcases eventually_atTop.1 hev with ⟨N, hN⟩
    rcases (frequently_atTop.1 hf) N with ⟨k, hk, hkv⟩
    have hvr : v ≤ r := le_trans hkv (hN k hk)
    rw [hreq]
    exact_mod_cast hvr

/-- For any finite-state quantitative automaton `A` and rational threshold `v`, the threshold
$\omega$-languages for `Inf`, `Sup`, `LimInf`, and `LimSup` are $\omega$-regular in `Cslib`. -/
theorem thresholdLang_isRegular_basic [Finite Sym] [Finite Q] (A : QuantAutomaton Sym Q)
    (v : ℚ) :
    (thresholdLang A valInf v).IsRegular ∧
    (thresholdLang A valSup v).IsRegular ∧
    (thresholdLang A valLimInf v).IsRegular ∧
    (thresholdLang A valLimSup v).IsRegular := by
  let _ : Fintype Sym := Fintype.ofFinite Sym
  let _ : Fintype Q := Fintype.ofFinite Q
  let eQ : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let B : QuantAutomaton Sym (Fin (Fintype.card Q)) := A.reindex (Equiv.refl Sym) eQ
  have hval_eq : ∀ (f : ωSequence ℚ → ℝ) (w : ωSequence Sym), B.val f w = A.val f w :=
    fun f w ↦ by
      have h := A.reindex_val (Equiv.refl Sym) eQ f w
      have hw : w.map (Equiv.refl Sym) = w := DFunLike.ext _ _ fun _ ↦ rfl
      rwa [hw] at h
  have hlang_eq : ∀ f, thresholdLang B f v = thresholdLang A f v := fun f ↦
    ωLanguage.mem_ext fun w ↦ by simp [hval_eq]
  rw [← hlang_eq valInf, ← hlang_eq valSup, ← hlang_eq valLimInf, ← hlang_eq valLimSup]
  let nQ := Fintype.card Q
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `valInf` Büchi automaton on `Fin nQ`
    let na : NA.Buchi (Fin nQ) Sym :=
      { Tr := fun q a q' ↦ ∃ x : ℚ, (x, q') ∈ B.trans q a ∧ v ≤ x
        start := {B.init}
        accept := Set.univ }
    refine (ωLanguage.isRegular_iff.{_, 0}).2
      ⟨Fin nQ, inferInstance, na, ωLanguage.mem_ext fun w ↦ ?_⟩
    rw [ωAcceptor.mem_language, mem_thresholdLang, (le_val_iff_exists_run_basic B w v).1]
    constructor
    · rintro ⟨ss, ⟨h0, htr⟩, _⟩
      have hchoose : ∀ k, ∃ x : ℚ, (x, ss (k + 1)) ∈ B.trans (ss k) (w k) ∧ v ≤ x := htr
      let ρ : Run B w :=
        ⟨ss, ⟨fun k ↦ (hchoose k).choose⟩, h0, fun k ↦ (hchoose k).choose_spec.1⟩
      exact ⟨ρ, (run_le_valInf_iff B ρ v).2 fun k ↦ (hchoose k).choose_spec.2⟩
    · rintro ⟨ρ, hρ⟩
      have hall := (run_le_valInf_iff B ρ v).1 hρ
      refine ⟨ρ.states, ⟨ρ.init_eq, fun k ↦ ⟨ρ.weights k, ρ.step k, hall k⟩⟩,
        frequently_atTop.2 fun N ↦ ⟨N, le_rfl, trivial⟩⟩
  · -- `valSup` Büchi automaton on `Fin nQ × Bool`
    let na : NA.Buchi (Fin nQ × Bool) Sym :=
      { Tr := fun s a s' ↦ ∃ x : ℚ, (x, s'.1) ∈ B.trans s.1 a ∧ s'.2 = (s.2 || decide (v ≤ x))
        start := {(B.init, false)}
        accept := { s | s.2 = true } }
    refine (ωLanguage.isRegular_iff.{_, 0}).2
      ⟨Fin nQ × Bool, inferInstance, na, ωLanguage.mem_ext fun w ↦ ?_⟩
    rw [ωAcceptor.mem_language, mem_thresholdLang, (le_val_iff_exists_run_basic B w v).2.1]
    constructor
    · rintro ⟨ss, ⟨h0, htr⟩, hacc⟩
      have hchoose : ∀ k, ∃ x : ℚ,
          (x, (ss (k + 1)).1) ∈ B.trans (ss k).1 (w k) ∧
            (ss (k + 1)).2 = ((ss k).2 || decide (v ≤ x)) := htr
      let ρ : Run B w :=
        ⟨ss.map Prod.fst, ⟨fun k ↦ (hchoose k).choose⟩, congrArg Prod.fst h0,
          fun k ↦ (hchoose k).choose_spec.1⟩
      refine ⟨ρ, (run_le_valSup_iff B ρ v).2 ?_⟩
      by_contra hnone
      push Not at hnone
      have hfalse : ∀ k, (ss k).2 = false := fun k ↦ by
        induction k with
        | zero => exact congrArg Prod.snd h0
        | succ t ih =>
          have hspec : (ss (t + 1)).2 = ((ss t).2 || decide (v ≤ ρ.weights t)) :=
            (hchoose t).choose_spec.2
          rw [hspec, ih, Bool.false_or, decide_eq_false_iff_not]
          exact not_le_of_gt (hnone t)
      rcases (frequently_atTop.1 hacc) 0 with ⟨k, _, hk⟩
      have htk : (ss k).2 = true := hk
      rw [hfalse k] at htk
      exact Bool.false_ne_true htk
    · rintro ⟨ρ, hρ⟩
      rcases (run_le_valSup_iff B ρ v).1 hρ with ⟨k0, hk0⟩
      let flag : ℕ → Bool := fun n ↦
        Nat.rec false (fun t b ↦ b || decide (v ≤ ρ.weights t)) n
      have hflag_ge : ∀ n ≥ k0 + 1, flag n = true := fun n hn ↦ by
        induction n with
        | zero => omega
        | succ t ih =>
          rcases Nat.eq_or_lt_of_le hn with heq | hlt
          · have htk : t = k0 := by omega
            subst htk
            change (flag t || decide (v ≤ ρ.weights t)) = true
            rw [decide_eq_true hk0, Bool.or_true]
          · change (flag t || decide (v ≤ ρ.weights t)) = true
            rw [ih (Nat.lt_succ_iff.1 hlt), Bool.true_or]
      let ss : ωSequence (Fin nQ × Bool) := ⟨fun n ↦ (ρ.states n, flag n)⟩
      refine ⟨ss, ⟨?_, fun k ↦ ⟨ρ.weights k, ρ.step k, rfl⟩⟩,
        frequently_atTop.2 fun N ↦ ⟨max N (k0 + 1), le_max_left _ _,
          hflag_ge _ (le_max_right _ _)⟩⟩
      change (ρ.states 0, false) = (B.init, false)
      rw [ρ.init_eq]
  · -- `valLimInf` Büchi automaton on `Fin nQ × Bool`
    let na : NA.Buchi (Fin nQ × Bool) Sym :=
      { Tr := fun s a s' ↦
          if s.2 = false then
            ∃ x : ℚ, (x, s'.1) ∈ B.trans s.1 a ∧ (s'.2 = false ∨ v ≤ x)
          else
            s'.2 = true ∧ ∃ x : ℚ, (x, s'.1) ∈ B.trans s.1 a ∧ v ≤ x
        start := {(B.init, false)}
        accept := { s | s.2 = true } }
    refine (ωLanguage.isRegular_iff.{_, 0}).2
      ⟨Fin nQ × Bool, inferInstance, na, ωLanguage.mem_ext fun w ↦ ?_⟩
    rw [ωAcceptor.mem_language, mem_thresholdLang, (le_val_iff_exists_run_basic B w v).2.2.1]
    constructor
    · rintro ⟨ss, ⟨h0, htr⟩, hacc⟩
      rcases (frequently_atTop.1 hacc) 0 with ⟨N, _, hN⟩
      have htrue_ge : ∀ k ≥ N, (ss k).2 = true := fun k hk ↦ by
        induction k with
        | zero =>
          have hN0 : N = 0 := by omega
          subst hN0
          exact hN
        | succ t ih =>
          rcases Nat.eq_or_lt_of_le hk with heq | hlt
          · rw [← heq]; exact hN
          · have ht := ih (Nat.lt_succ_iff.1 hlt)
            have hst := htr t
            dsimp [na] at hst
            simp only [ht, Bool.true_eq_false, ↓reduceIte] at hst
            exact hst.1
      have hchoose : ∀ k, ∃ x : ℚ, (x, (ss (k + 1)).1) ∈ B.trans (ss k).1 (w k) ∧
          (k ≥ N → v ≤ x) := fun k ↦ by
        have hst := htr k
        dsimp [na] at hst
        by_cases hk : k ≥ N
        · have ht := htrue_ge k hk
          simp only [ht, Bool.true_eq_false, ↓reduceIte] at hst
          rcases hst.2 with ⟨x, hmem, hvx⟩
          exact ⟨x, hmem, fun _ ↦ hvx⟩
        · by_cases hsf : (ss k).2 = false
          · simp only [hsf, ↓reduceIte] at hst
            rcases hst with ⟨x, hmem, _⟩
            exact ⟨x, hmem, fun h ↦ absurd h hk⟩
          · simp only [hsf] at hst
            rcases hst.2 with ⟨x, hmem, hvx⟩
            exact ⟨x, hmem, fun _ ↦ hvx⟩
      let ρ : Run B w :=
        ⟨ss.map Prod.fst, ⟨fun k ↦ (hchoose k).choose⟩, congrArg Prod.fst h0,
          fun k ↦ (hchoose k).choose_spec.1⟩
      exact ⟨ρ, (run_le_valLimInf_iff B ρ v).2 ⟨N, fun k hk ↦ (hchoose k).choose_spec.2 hk⟩⟩
    · rintro ⟨ρ, hρ⟩
      rcases (run_le_valLimInf_iff B ρ v).1 hρ with ⟨N, hN⟩
      let ss : ωSequence (Fin nQ × Bool) := ⟨fun k ↦ (ρ.states k, decide (N + 1 ≤ k))⟩
      refine ⟨ss, ⟨?_, fun k ↦ ?_⟩,
        frequently_atTop.2 fun M ↦ ⟨max M (N + 1), le_max_left _ _, by
          change decide (N + 1 ≤ max M (N + 1)) = true
          exact decide_eq_true (le_max_right _ _)⟩⟩
      · change (ρ.states 0, decide (N + 1 ≤ 0)) = (B.init, false)
        simp [ρ.init_eq]
      · dsimp [na, ss]
        by_cases hk : N + 1 ≤ k
        · have h1 : decide (N + 1 ≤ k) = true := decide_eq_true hk
          have h2 : decide (N + 1 ≤ k + 1) = true := decide_eq_true (by omega)
          simp only [h1, Bool.true_eq_false, ↓reduceIte]
          exact ⟨h2, ρ.weights k, ρ.step k, hN k (by omega)⟩
        · have h1 : decide (N + 1 ≤ k) = false := decide_eq_false hk
          simp only [h1, ↓reduceIte]
          by_cases hk1 : N + 1 ≤ k + 1
          · exact ⟨ρ.weights k, ρ.step k, Or.inr (hN k (by omega))⟩
          · exact ⟨ρ.weights k, ρ.step k, Or.inl (decide_eq_false hk1)⟩
  · -- `valLimSup` Büchi automaton on `Fin nQ × Bool`
    let na : NA.Buchi (Fin nQ × Bool) Sym :=
      { Tr := fun s a s' ↦ ∃ x : ℚ, (x, s'.1) ∈ B.trans s.1 a ∧ s'.2 = decide (v ≤ x)
        start := {(B.init, false)}
        accept := { s | s.2 = true } }
    refine (ωLanguage.isRegular_iff.{_, 0}).2
      ⟨Fin nQ × Bool, inferInstance, na, ωLanguage.mem_ext fun w ↦ ?_⟩
    rw [ωAcceptor.mem_language, mem_thresholdLang, (le_val_iff_exists_run_basic B w v).2.2.2]
    constructor
    · rintro ⟨ss, ⟨h0, htr⟩, hacc⟩
      have hchoose : ∀ k, ∃ x : ℚ,
          (x, (ss (k + 1)).1) ∈ B.trans (ss k).1 (w k) ∧
            (ss (k + 1)).2 = decide (v ≤ x) := htr
      let ρ : Run B w :=
        ⟨ss.map Prod.fst, ⟨fun k ↦ (hchoose k).choose⟩, congrArg Prod.fst h0,
          fun k ↦ (hchoose k).choose_spec.1⟩
      refine ⟨ρ, (run_le_valLimSup_iff B ρ v).2 (frequently_atTop.2 fun N ↦ ?_)⟩
      rcases (frequently_atTop.1 hacc) (N + 1) with ⟨m, hm, hm_acc⟩
      have hm_pos : 0 < m := by omega
      refine ⟨m - 1, by omega, ?_⟩
      have hspec : (ss (m - 1 + 1)).2 = decide (v ≤ ρ.weights (m - 1)) :=
        (hchoose (m - 1)).choose_spec.2
      rw [show m - 1 + 1 = m from by omega] at hspec
      have hm_true : (ss m).2 = true := hm_acc
      rw [hm_true] at hspec
      exact of_decide_eq_true hspec.symm
    · rintro ⟨ρ, hρ⟩
      have hfreq := (run_le_valLimSup_iff B ρ v).1 hρ
      let fl : ℕ → Bool
        | 0 => false
        | k + 1 => decide (v ≤ ρ.weights k)
      let ss : ωSequence (Fin nQ × Bool) := ⟨fun k ↦ (ρ.states k, fl k)⟩
      refine ⟨ss, ⟨?_, fun k ↦ ⟨ρ.weights k, ρ.step k, rfl⟩⟩,
        frequently_atTop.2 fun N ↦ ?_⟩
      · change (ρ.states 0, false) = (B.init, false)
        rw [ρ.init_eq]
      · rcases (frequently_atTop.1 hfreq) N with ⟨k, hk, hkv⟩
        refine ⟨k + 1, by omega, ?_⟩
        change decide (v ≤ ρ.weights k) = true
        exact decide_eq_true hkv

/-- Every negative instance of inclusion between basic quantitative automata (`Inf`, `Sup`,
`LimInf`, `LimSup`) has an ultimately periodic counterexample witness (`main.tex:544-547`). -/
theorem exists_ultimatelyPeriodic_inclusion_witness_basic [Finite Sym] [Finite Q] [Finite Q']
    [Nonempty Sym] (A : QuantAutomaton Sym Q) (B : QuantAutomaton Sym Q')
    {f : ωSequence ℚ → ℝ} (hf : f ∈ ({valInf, valSup, valLimInf, valLimSup} : Set _))
    (hnot : ¬ A.IsIncluded f B) :
    ∃ w : ωSequence Sym, IsUltimatelyPeriodic w ∧ B.val f w < A.val f w := by
  let _ : Fintype Sym := Fintype.ofFinite Sym
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype Q' := Fintype.ofFinite Q'
  rw [QuantAutomaton.isIncluded_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨w0, hw0⟩
  have hr : ∃ r : ℚ, A.val f w0 = (r : ℝ) := by
    have hatt := val_attained_basic A w0
    rcases hf with rfl | rfl | rfl | rfl
    · rcases hatt.1 with ⟨_, h1, r, _, hr⟩; exact ⟨r, h1.symm.trans hr⟩
    · rcases hatt.2.1 with ⟨_, h1, r, _, hr⟩; exact ⟨r, h1.symm.trans hr⟩
    · rcases hatt.2.2.1 with ⟨_, h1, r, _, hr⟩; exact ⟨r, h1.symm.trans hr⟩
    · rcases hatt.2.2.2 with ⟨_, h1, r, _, hr⟩; exact ⟨r, h1.symm.trans hr⟩
  rcases hr with ⟨v, hv⟩
  let eSym : Sym ≃ Fin (Fintype.card Sym) := Fintype.equivFin Sym
  have hcard : 0 < Fintype.card Sym := Fintype.card_pos
  let _ : Inhabited (Fin (Fintype.card Sym)) := ⟨⟨0, hcard⟩⟩
  let AFin := A.reindex eSym (Equiv.refl Q)
  let BFin := B.reindex eSym (Equiv.refl Q')
  have hregA : (thresholdLang AFin f v).IsRegular := by
    have h := thresholdLang_isRegular_basic AFin v
    rcases hf with rfl | rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  have hregB : (thresholdLang BFin f v).IsRegular := by
    have h := thresholdLang_isRegular_basic BFin v
    rcases hf with rfl | rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  let L : ωLanguage (Fin (Fintype.card Sym)) :=
    thresholdLang AFin f v ⊓ (thresholdLang BFin f v)ᶜ
  have hLreg : L.IsRegular := hregA.inf hregB.compl
  have hLne : ∃ w, w ∈ L := by
    refine ⟨w0.map eSym, ?_⟩
    rw [ωLanguage.mem_inf, ωLanguage.mem_compl, mem_thresholdLang, mem_thresholdLang,
      A.reindex_val, B.reindex_val, hv]
    exact ⟨le_rfl, not_le_of_gt (hv ▸ hw0)⟩
  obtain ⟨wFin, hupFin, hwFin⟩ := exists_ultimatelyPeriodic_of_isRegular_nonempty hLreg hLne
  rw [ωLanguage.mem_inf, ωLanguage.mem_compl, mem_thresholdLang, mem_thresholdLang] at hwFin
  let w : ωSequence Sym := wFin.map eSym.symm
  have hmap : w.map eSym = wFin := DFunLike.ext _ _ fun k ↦ eSym.apply_symm_apply (wFin k)
  refine ⟨w, isUltimatelyPeriodic_map hupFin, ?_⟩
  have hA : (v : ℝ) ≤ A.val f w := by
    rw [← A.reindex_val eSym (Equiv.refl Q) f w, hmap]; exact hwFin.1
  have hB : B.val f w < (v : ℝ) := by
    rw [← B.reindex_val eSym (Equiv.refl Q') f w, hmap]; exact lt_of_not_ge hwFin.2
  exact lt_of_lt_of_le hB hA

/-- Every negative instance of universality for a basic quantitative automaton (`Inf`, `Sup`,
`LimInf`, `LimSup`) has an ultimately periodic counterexample witness. -/
theorem exists_ultimatelyPeriodic_not_universal_basic [Finite Sym] [Finite Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ}
    (hf : f ∈ ({valInf, valSup, valLimInf, valLimSup} : Set _)) (v : ℚ)
    (hnot : ¬ A.IsUniversal f v) :
    ∃ w : ωSequence Sym, IsUltimatelyPeriodic w ∧ A.val f w < (v : ℝ) := by
  let _ : Fintype Sym := Fintype.ofFinite Sym
  let _ : Fintype Q := Fintype.ofFinite Q
  rw [QuantAutomaton.isUniversal_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨w0, hw0⟩
  let eSym : Sym ≃ Fin (Fintype.card Sym) := Fintype.equivFin Sym
  have hcard : 0 < Fintype.card Sym := Fintype.card_pos
  let _ : Inhabited (Fin (Fintype.card Sym)) := ⟨⟨0, hcard⟩⟩
  let AFin := A.reindex eSym (Equiv.refl Q)
  have hregA : (thresholdLang AFin f v).IsRegular := by
    have h := thresholdLang_isRegular_basic AFin v
    rcases hf with rfl | rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  have hne : ∃ w, w ∈ (thresholdLang AFin f v)ᶜ := by
    refine ⟨w0.map eSym, ?_⟩
    rw [ωLanguage.mem_compl, mem_thresholdLang, A.reindex_val]
    exact not_le_of_gt hw0
  obtain ⟨wFin, hupFin, hwFin⟩ := exists_ultimatelyPeriodic_of_isRegular_nonempty hregA.compl hne
  rw [ωLanguage.mem_compl, mem_thresholdLang] at hwFin
  let w : ωSequence Sym := wFin.map eSym.symm
  have hmap : w.map eSym = wFin := DFunLike.ext _ _ fun k ↦ eSym.apply_symm_apply (wFin k)
  refine ⟨w, isUltimatelyPeriodic_map hupFin, ?_⟩
  rw [← A.reindex_val eSym (Equiv.refl Q) f w, hmap]
  exact lt_of_not_ge hwFin

/-- Every negative instance of equivalence between basic quantitative automata (`Inf`, `Sup`,
`LimInf`, `LimSup`) has an ultimately periodic counterexample witness. -/
theorem exists_ultimatelyPeriodic_not_equiv_basic [Finite Sym] [Finite Q] [Finite Q']
    [Nonempty Sym] (A : QuantAutomaton Sym Q) (B : QuantAutomaton Sym Q')
    {f : ωSequence ℚ → ℝ} (hf : f ∈ ({valInf, valSup, valLimInf, valLimSup} : Set _))
    (hnot : ¬ A.IsEquiv f B) :
    ∃ w : ωSequence Sym, IsUltimatelyPeriodic w ∧ A.val f w ≠ B.val f w := by
  by_cases hAB : A.IsIncluded f B
  · have hBA : ¬ B.IsIncluded f A := fun hBA ↦
      hnot ((A.isEquiv_iff f B).2 fun w ↦
        le_antisymm ((A.isIncluded_iff f B).1 hAB w) ((B.isIncluded_iff f A).1 hBA w))
    obtain ⟨w, hup, hlt⟩ := exists_ultimatelyPeriodic_inclusion_witness_basic B A hf hBA
    exact ⟨w, hup, ne_of_lt hlt⟩
  · obtain ⟨w, hup, hlt⟩ := exists_ultimatelyPeriodic_inclusion_witness_basic A B hf hAB
    exact ⟨w, hup, ne_of_gt hlt⟩

end BasicAttainmentAndBuchi

end Papers.arxiv_2501_16088

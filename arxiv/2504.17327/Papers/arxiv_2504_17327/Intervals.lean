module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, Eva Rotenberg, Daniel
   Rutschmann, "Simpler Universally Optimal Dijkstra", arXiv:2504.17327,
   https://arxiv.org/abs/2504.17327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2504_17327.Dijkstra
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log

/-!
# Timestamp Intervals and Linearizations (Section 4)

Formalizes the core interval-to-linearization machinery of Section 4 of `arXiv:2504.17327`:

* `RealizesOrder` and `intervalLinearizations`: the set `Z` of permutations realizable by distinct
  real numbers `r_i ∈ [a_i, b_i]`.
* Lemma `\ref{lemm:points_define_linearizations}` (`main.tex:415-429`): every ordering realizable
  from Dijkstra's timestamp intervals `[a_v, b_v]` is a valid linearization of `(G, s)`, hence
  `|Z| ≤ ℓ(G, s)`.
* Counterexample to the literal statement of Lemma `\ref{lemm:intervals_to_linearizations}`
  (`main.tex:434-438`, Finding 1): without an ambient range bound on `[a_i, b_i]`, the sum
  `∑ log₂(b_i - a_i)` can exceed `K * (n + log₂ |Z|)` for every constant `K` even for `n = 1`.
* Repaired Lemma `\ref{lemm:intervals_to_linearizations}` (`main.tex:434-446`): when all `n`
  integer intervals lie in `[c, c + n]`, `(∏ (b_i - a_i)) * n! ≤ |Z| * n^n`, hence
  `∏ (b_i - a_i) ≤ |Z| * e^n` and `∑ log₂(b_i - a_i) ≤ n * log₂ e + log₂ |Z|`.

## Main definitions

* `Papers.arxiv_2504_17327.RealizesOrder`
* `Papers.arxiv_2504_17327.intervalLinearizations`
* `Papers.arxiv_2504_17327.RealizesFinOrder`
* `Papers.arxiv_2504_17327.finIntervalLinearizations`

## Main results

* `Papers.arxiv_2504_17327.points_define_linearizations`:
  Lemma `\ref{lemm:points_define_linearizations}`.
* `Papers.arxiv_2504_17327.literal_intervals_to_linearizations_false`:
  Counterexample to literal Lemma `\ref{lemm:intervals_to_linearizations}` (`main.tex:434-438`).
* `Papers.arxiv_2504_17327.intervals_to_linearizations_repaired`:
  Repaired Lemma `\ref{lemm:intervals_to_linearizations}` (`main.tex:434-446`).
-/

public section

namespace Papers.arxiv_2504_17327

universe u v

section IntervalDefs

variable {ι : Type u} [Fintype ι]

/-- A permutation `L : Fin (Fintype.card ι) ≃ ι` is realized by intervals `[a i, b i]` if there
exist real values `r i ∈ [a i, b i]` strictly increasing along `L`. -/
def RealizesOrder (a b : ι → ℝ) (L : Fin (Fintype.card ι) ≃ ι) : Prop :=
  ∃ r : ι → ℝ, (∀ i, a i ≤ r i ∧ r i ≤ b i) ∧ StrictMono (fun k ↦ r (L k))

theorem realizesOrder_iff {a b : ι → ℝ} {L : Fin (Fintype.card ι) ≃ ι} :
    RealizesOrder a b L ↔
      ∃ r : ι → ℝ, (∀ i, a i ≤ r i ∧ r i ≤ b i) ∧ StrictMono (fun k ↦ r (L k)) := by
  rfl

/-- The finite set `Z` of all linear orders realizable by `r_i ∈ [a_i, b_i]` (`main.tex:436`). -/
noncomputable def intervalLinearizations (a b : ι → ℝ) : Finset (Fin (Fintype.card ι) ≃ ι) := by
  classical
  exact Finset.univ.filter (RealizesOrder a b)

theorem mem_intervalLinearizations_iff (a b : ι → ℝ) (L : Fin (Fintype.card ι) ≃ ι) :
    L ∈ intervalLinearizations a b ↔ RealizesOrder a b L := by
  classical
  simp [intervalLinearizations]

/-- `Fin n`-specialized realizability predicate using `Fin n ≃ Fin n`. -/
def RealizesFinOrder {n : ℕ} (a b : Fin n → ℝ) (L : Fin n ≃ Fin n) : Prop :=
  ∃ r : Fin n → ℝ, (∀ i, a i ≤ r i ∧ r i ≤ b i) ∧ StrictMono (fun k ↦ r (L k))

theorem realizesFinOrder_iff {n : ℕ} {a b : Fin n → ℝ} {L : Fin n ≃ Fin n} :
    RealizesFinOrder a b L ↔
      ∃ r : Fin n → ℝ, (∀ i, a i ≤ r i ∧ r i ≤ b i) ∧ StrictMono (fun k ↦ r (L k)) := by
  rfl

/-- `Fin n`-specialized finite set of realizable permutations `Fin n ≃ Fin n`. -/
noncomputable def finIntervalLinearizations {n : ℕ} (a b : Fin n → ℝ) :
    Finset (Fin n ≃ Fin n) := by
  classical
  exact Finset.univ.filter (RealizesFinOrder a b)

theorem mem_finIntervalLinearizations_iff {n : ℕ} (a b : Fin n → ℝ) (L : Fin n ≃ Fin n) :
    L ∈ finIntervalLinearizations a b ↔ RealizesFinOrder a b L := by
  classical
  simp [finIntervalLinearizations]

/-- Any injective function `f : ι → ℝ` determines a sorting bijection
`L : Fin (Fintype.card ι) ≃ ι` making `f ∘ L` strictly increasing. -/
theorem exists_sort_equiv {f : ι → ℝ} (hf : Function.Injective f) :
    ∃ L : Fin (Fintype.card ι) ≃ ι, StrictMono (fun k ↦ f (L k)) := by
  classical
  let S : Finset ℝ := Finset.univ.image f
  have hScard : S.card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
  let eS : Fin (Fintype.card ι) ≃o S := S.orderIsoOfFin hScard
  let invF : S → ι := fun r ↦ Classical.choose (Finset.mem_image.mp r.2)
  have hinvF_spec : ∀ r : S, f (invF r) = r.1 := fun r ↦
    (Classical.choose_spec (Finset.mem_image.mp r.2)).2
  have hinvF_inj : Function.Injective invF := fun r₁ r₂ h ↦ Subtype.ext <| by
    rw [← hinvF_spec r₁, ← hinvF_spec r₂, h]
  let L : Fin (Fintype.card ι) ≃ ι :=
    Equiv.ofBijective (invF ∘ eS) ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinvF_inj.comp eS.injective, by simp⟩)
  refine ⟨L, fun i j hij ↦ ?_⟩
  change f (invF (eS i)) < f (invF (eS j))
  rw [hinvF_spec, hinvF_spec]
  exact eS.strictMono hij

/-- `Fin n`-specialized sorting bijection for an injective function `f : Fin n → ℝ`. -/
theorem exists_sort_fin {n : ℕ} {f : Fin n → ℝ} (hf : Function.Injective f) :
    ∃ L : Fin n ≃ Fin n, StrictMono (fun k ↦ f (L k)) := by
  obtain ⟨L, hL⟩ := exists_sort_equiv hf
  let eC : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  refine ⟨eC.trans L, fun i j hij ↦ ?_⟩
  exact hL (show (eC i).1 < (eC j).1 from hij)

/-- Any strictly monotone endomorphism of `Fin n` is the identity. -/
theorem strictMono_fin_eq_id {n : ℕ} {f : Fin n ≃ Fin n} (hf : StrictMono f) :
    ∀ k : Fin n, f k = k := by
  have hle : ∀ {g : Fin n → Fin n}, StrictMono g → ∀ k : Fin n, k ≤ g k := by
    intro g hg ⟨k, hk⟩
    induction k with
    | zero => exact Fin.mk_le_mk.mpr (Nat.zero_le _)
    | succ m ih =>
      have h1 : g ⟨m, Nat.lt_of_succ_lt hk⟩ < g ⟨m + 1, hk⟩ :=
        hg (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      have h2 : m ≤ (g ⟨m, Nat.lt_of_succ_lt hk⟩).1 := ih (Nat.lt_of_succ_lt hk)
      exact Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt h2 h1))
  have hsym : StrictMono f.symm := fun a b hab ↦ by
    by_contra hnot
    push Not at hnot
    have hge := hf.monotone hnot
    simp only [Equiv.apply_symm_apply] at hge
    exact (not_le_of_gt hab) hge
  intro k
  apply le_antisymm
  · have h := hle hsym (f k)
    rwa [Equiv.symm_apply_apply] at h
  · exact hle hf k

/-- `finIntervalLinearizations` has the same cardinality as `intervalLinearizations` on `Fin n`. -/
theorem card_finIntervalLinearizations_eq {n : ℕ} (a b : Fin n → ℝ) :
    (finIntervalLinearizations a b).card = (intervalLinearizations a b).card := by
  classical
  let eC : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  let Φ : (Fin n ≃ Fin n) ≃ (Fin (Fintype.card (Fin n)) ≃ Fin n) :=
    { toFun := fun L ↦ eC.trans L
      invFun := fun L ↦ eC.symm.trans L
      left_inv := fun L ↦ by ext k; simp [eC]
      right_inv := fun L ↦ by ext k; simp [eC] }
  refine Finset.card_bij (fun L _ ↦ Φ L) ?_ ?_ ?_
  · intro L hL
    rw [mem_finIntervalLinearizations_iff] at hL
    rw [mem_intervalLinearizations_iff]
    obtain ⟨r, hr, hm⟩ := hL
    exact ⟨r, hr, fun i j hij ↦ hm (show (eC i).1 < (eC j).1 from hij)⟩
  · intro L₁ _ L₂ _ h
    exact Φ.injective h
  · intro L hL
    refine ⟨Φ.symm L, ?_, Φ.apply_symm_apply L⟩
    rw [mem_intervalLinearizations_iff] at hL
    rw [mem_finIntervalLinearizations_iff]
    obtain ⟨r, hr, hm⟩ := hL
    exact ⟨r, hr, fun i j hij ↦ hm (show (eC.symm i).1 < (eC.symm j).1 from hij)⟩

/-- If `a i < b i` for all `i`, at least one linear order is realizable (`|Z| ≥ 1`). -/
theorem finIntervalLinearizations_nonempty {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    (finIntervalLinearizations a b).Nonempty := by
  classical
  suffices h : ∃ r : Fin n → ℝ, (∀ i, a i ≤ r i ∧ r i ≤ b i) ∧ Function.Injective r by
    obtain ⟨r, hr, hinj⟩ := h
    obtain ⟨L, hL⟩ := exists_sort_fin hinj
    exact ⟨L, (mem_finIntervalLinearizations_iff a b L).mpr ⟨r, hr, hL⟩⟩
  have hstep : ∀ (k : ℕ) (hk : k ≤ n),
      ∃ r : Fin k → ℝ, (∀ i : Fin k, a ⟨i.1, by omega⟩ ≤ r i ∧ r i ≤ b ⟨i.1, by omega⟩) ∧
        Function.Injective r := by
    intro k
    induction k with
    | zero => intro _; exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ k ih =>
      intro hk
      obtain ⟨r, hr, hinj⟩ := ih (by omega)
      have hinf : (Set.Ioo (a ⟨k, hk⟩) (b ⟨k, hk⟩)).Infinite := Set.Ioo_infinite (hab ⟨k, hk⟩)
      have hfin : (Set.range r).Finite := Set.finite_range r
      obtain ⟨x, hxIoo, hxNot⟩ := (hinf.sdiff hfin).nonempty
      refine ⟨fun i ↦ if hi : i.1 < k then r ⟨i.1, hi⟩ else x, ?_, ?_⟩
      · intro i
        by_cases hi : i.1 < k
        · simp only [hi, ↓reduceDIte]
          exact hr ⟨i.1, hi⟩
        · have hik : i.1 = k := by omega
          simp only [hi, ↓reduceDIte]
          have heq : (⟨i.1, by omega⟩ : Fin n) = ⟨k, hk⟩ := Fin.ext hik
          rw [heq]
          exact ⟨hxIoo.1.le, hxIoo.2.le⟩
      · intro i j hij
        by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
        · simp only [hi, hj, ↓reduceDIte] at hij
          exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) (hinj hij))
        · simp only [hi, hj, ↓reduceDIte] at hij
          exact (hxNot ⟨⟨i.1, hi⟩, hij⟩).elim
        · simp only [hi, hj, ↓reduceDIte] at hij
          exact (hxNot ⟨⟨j.1, hj⟩, hij.symm⟩).elim
        · exact Fin.ext (by omega)
  obtain ⟨r, hr, hinj⟩ := hstep n le_rfl
  exact ⟨r, fun i ↦ hr i, hinj⟩

/-- If `a i < b i` for all `i : Fin n`, `intervalLinearizations a b` is nonempty. -/
theorem intervalLinearizations_nonempty {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) :
    (intervalLinearizations a b).Nonempty := by
  rw [← Finset.card_pos, ← card_finIntervalLinearizations_eq]
  exact Finset.card_pos.mpr (finIntervalLinearizations_nonempty hab)

/-- Invariance of `|intervalLinearizations|` under uniform shift and index reindexing. -/
theorem card_intervalLinearizations_reindex {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (e : α ≃ β) (c : ℝ) (a b : β → ℝ) :
    (intervalLinearizations (fun i ↦ a (e i) - c) (fun i ↦ b (e i) - c)).card =
      (intervalLinearizations a b).card := by
  classical
  have hcard : Fintype.card α = Fintype.card β := Fintype.card_congr e
  let eFin : Fin (Fintype.card α) ≃ Fin (Fintype.card β) := finCongr hcard
  let Φ : (Fin (Fintype.card α) ≃ α) ≃ (Fin (Fintype.card β) ≃ β) :=
    { toFun := fun L ↦ (eFin.symm.trans L).trans e
      invFun := fun L ↦ (eFin.trans L).trans e.symm
      left_inv := fun L ↦ by ext k; simp [eFin]
      right_inv := fun L ↦ by ext k; simp [eFin] }
  refine Finset.card_bij (fun L _ ↦ Φ L) ?_ ?_ ?_
  · intro L hL
    rw [mem_intervalLinearizations_iff] at hL ⊢
    obtain ⟨r, hr, hmono⟩ := hL
    refine ⟨fun y ↦ r (e.symm y) + c, fun y ↦ ?_, fun i j hij ↦ ?_⟩
    · have h := hr (e.symm y)
      simp only [Equiv.apply_symm_apply] at h
      constructor <;> linarith
    · simp only [Φ, Equiv.coe_fn_mk, Equiv.trans_apply, Equiv.symm_apply_apply]
      have hlt : eFin.symm i < eFin.symm j := show (eFin.symm i).1 < (eFin.symm j).1 from hij
      linarith [hmono hlt]
  · intro L₁ _ L₂ _ h
    exact Φ.injective h
  · intro L hL
    refine ⟨Φ.symm L, ?_, Φ.apply_symm_apply L⟩
    rw [mem_intervalLinearizations_iff] at hL ⊢
    obtain ⟨r, hr, hmono⟩ := hL
    refine ⟨fun x ↦ r (e x) - c, fun x ↦ ?_, fun i j hij ↦ ?_⟩
    · have h := hr (e x)
      constructor <;> linarith
    · simp only [Φ, Equiv.coe_fn_symm_mk, Equiv.trans_apply, Equiv.apply_symm_apply]
      have hlt : eFin i < eFin j := show (eFin i).1 < (eFin j).1 from hij
      linarith [hmono hlt]

end IntervalDefs

/-! ## Lemma `\ref{lemm:points_define_linearizations}` (`main.tex:415-429`) -/

section PointsDefineLinearizations

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Lemma `\ref{lemm:points_define_linearizations}` (`main.tex:415-429`):
every ordering of `V \ {s}` realized by distinct real values `r_v ∈ [a_v, b_v]` from Dijkstra's
timestamp intervals is a valid linearization of `(G, s)`. -/
theorem points_define_linearizations (G : Digraph V) {w : V → V → ℝ} (hw : IsPosWeight G w)
    {s : V} (hreach : AllReachable G s)
    {L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s}}
    (hL : RealizesOrder
      (fun v : {v : V // v ≠ s} ↦ ((dijkstraRun G w s).pushTimeVal v.1 : ℝ))
      (fun v : {v : V // v ≠ s} ↦ ((dijkstraRun G w s).popTimeVal v.1 : ℝ)) L) :
    IsLinearization G s L := by
  classical
  obtain ⟨r, hr_bounds, hr_mono⟩ := hL
  obtain ⟨_, _, _, _, _, _, _, _, hts, _, hpar_all⟩ := dijkstraRun_correct G hw hreach
  set res := dijkstraRun G w s
  let par : {v : V // v ≠ s} → V := fun v ↦ Classical.choose (hpar_all v.1 v.2)
  have hpar_adj : ∀ v : {v : V // v ≠ s}, G.Adj (par v) v.1 := fun v ↦
    (Classical.choose_spec (hpar_all v.1 v.2)).2.1
  have hpar_ts : ∀ v : {v : V // v ≠ s}, res.popTimeVal (par v) ≤ res.pushTimeVal v.1 := fun v ↦
    (Classical.choose_spec (hpar_all v.1 v.2)).2.2.2
  let rk : V → ℝ := fun v ↦ if hv : v = s then 0 else ((L.symm ⟨v, hv⟩).1 + 1 : ℝ)
  have hrk_s : rk s = 0 := by simp [rk]
  have hrk_nn : ∀ v, 0 ≤ rk v := fun v ↦ by
    by_cases hv : v = s
    · simp [rk, hv]
    · simp only [rk, hv, ↓reduceDIte]
      positivity
  have hrk_lt : ∀ v : {v : V // v ≠ s}, rk (par v) < rk v.1 := by
    intro v
    simp only [rk, v.2, ↓reduceDIte]
    by_cases hp : par v = s
    · simp only [hp, ↓reduceDIte]
      positivity
    · simp only [hp, ↓reduceDIte]
      obtain ⟨a_v, b_v, hap_v, hbp_v, _, hab_v, _⟩ := hts v.1 v.2
      have hlt_pop : res.pushTimeVal v.1 < res.popTimeVal v.1 := by
        rw [DijkstraState.pushTimeVal_eq, DijkstraState.popTimeVal_eq, hap_v, hbp_v]
        exact hab_v
      have hpv_ne : (⟨par v, hp⟩ : {x : V // x ≠ s}) ≠ v := by
        intro heq
        have hval : par v = v.1 := congrArg Subtype.val heq
        have hle := hpar_ts v
        rw [hval] at hle
        omega
      have hr_le : r ⟨par v, hp⟩ ≤ r v := by
        have h1 : r ⟨par v, hp⟩ ≤ (res.popTimeVal (par v) : ℝ) := (hr_bounds ⟨par v, hp⟩).2
        have h2 : (res.popTimeVal (par v) : ℝ) ≤ (res.pushTimeVal v.1 : ℝ) := by
          exact_mod_cast hpar_ts v
        have h3 : (res.pushTimeVal v.1 : ℝ) ≤ r v := (hr_bounds v).1
        linarith
      have hr_ne : r ⟨par v, hp⟩ ≠ r v := by
        intro heq
        have h1 : r (L (L.symm ⟨par v, hp⟩)) = r (L (L.symm v)) := by simpa using heq
        exact hpv_ne (L.symm.injective (hr_mono.injective h1))
      have hr_lt : r ⟨par v, hp⟩ < r v := lt_of_le_of_ne hr_le hr_ne
      have hidx_lt : L.symm ⟨par v, hp⟩ < L.symm v := by
        by_contra hnot
        push Not at hnot
        have hge := hr_mono.monotone hnot
        simp only [Equiv.apply_symm_apply] at hge
        linarith
      have hnat : (L.symm ⟨par v, hp⟩).1 < (L.symm v).1 := hidx_lt
      exact_mod_cast Nat.add_lt_add_right hnat 1
  let M : ℝ := (Fintype.card {v : V // v ≠ s} : ℝ) + 2
  have hM : ∀ v, rk v < M := fun v ↦ by
    by_cases hv : v = s
    · simp only [rk, hv, ↓reduceDIte, M]; positivity
    · simp only [rk, hv, ↓reduceDIte, M]
      have hlt : (L.symm ⟨v, hv⟩).1 < Fintype.card {v : V // v ≠ s} := (L.symm ⟨v, hv⟩).2
      have hltR : ((L.symm ⟨v, hv⟩).1 : ℝ) < (Fintype.card {v : V // v ≠ s} : ℝ) := by
        exact_mod_cast hlt
      linarith
  obtain ⟨w', hw'_pos, _, _, hw'_dist⟩ :=
    spDist_eq_rank_of_arborescence G par hpar_adj rk hrk_s hrk_nn hrk_lt M hM
  have hdist_ord : IsDistOrder G w' s L := IsDistOrder.mk G fun i j hij ↦ by
    dsimp only
    rw [hw'_dist (L i).1, hw'_dist (L j).1]
    simp only [rk, (L i).2, (L j).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
    have hnat : i.1 < j.1 := hij
    exact_mod_cast Nat.add_lt_add_right hnat 1
  have hdist : HasDistinctDists G w' s := hasDistinctDists_of_isDistOrder G hw'_pos hreach hdist_ord
  exact (isLinearization_iff G).mpr ⟨w', hw'_pos, hdist, hdist_ord⟩

/-- Cardinality corollary of Lemma `\ref{lemm:points_define_linearizations}`: `|Z| ≤ ℓ(G, s)`. -/
theorem card_dijkstra_intervalLinearizations_le (G : Digraph V) {w : V → V → ℝ}
    (hw : IsPosWeight G w) {s : V} (hreach : AllReachable G s) :
    (intervalLinearizations
      (fun v : {v : V // v ≠ s} ↦ ((dijkstraRun G w s).pushTimeVal v.1 : ℝ))
      (fun v : {v : V // v ≠ s} ↦ ((dijkstraRun G w s).popTimeVal v.1 : ℝ))).card ≤
      numLinearizations G s := by
  rw [numLinearizations_eq]
  refine Finset.card_le_card fun L hL ↦ ?_
  rw [mem_intervalLinearizations_iff] at hL
  rw [mem_linearizations_iff]
  exact points_define_linearizations G hw hreach hL

end PointsDefineLinearizations

/-! ## Finding 1: Counterexample and Repaired Lemma `\ref{lemm:intervals_to_linearizations}` -/

section IntervalsToLinearizations

/-- Counterexample to the literal statement of Lemma `\ref{lemm:intervals_to_linearizations}`
(`main.tex:434-438`, Finding 1): without an ambient range bound on the `n` integer intervals
`[a_i, b_i]`, for EVERY constant `K : ℝ`, even with `n = 1` interval `[0, M]` of integer length
`M ≥ 1`, `∑ log₂(b_i - a_i) > K * (n + log₂ |Z|)`. -/
theorem literal_intervals_to_linearizations_false (K : ℝ) :
    ∃ (a b : Fin 1 → ℕ), (∀ i, a i + 1 ≤ b i) ∧
      K * (1 + Real.logb 2
        ((intervalLinearizations (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ))).card : ℝ)) <
      ∑ i : Fin 1, Real.logb 2 ((b i - a i : ℕ) : ℝ) := by
  let k : ℕ := Nat.ceil (max K 0) + 1
  refine ⟨fun _ ↦ 0, fun _ ↦ 2 ^ k, fun _ ↦ by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega, ?_⟩
  have hZcard : (intervalLinearizations (fun _ : Fin 1 ↦ ((0 : ℕ) : ℝ))
      (fun _ : Fin 1 ↦ ((2 ^ k : ℕ) : ℝ))).card = 1 := by
    rw [← card_finIntervalLinearizations_eq]
    have hpos : 1 ≤ (finIntervalLinearizations (fun _ : Fin 1 ↦ ((0 : ℕ) : ℝ))
        (fun _ : Fin 1 ↦ ((2 ^ k : ℕ) : ℝ))).card := by
      refine Finset.card_pos.mpr (finIntervalLinearizations_nonempty fun _ ↦ ?_)
      have : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_two_pow
      exact_mod_cast this
    have hle : (finIntervalLinearizations (fun _ : Fin 1 ↦ ((0 : ℕ) : ℝ))
        (fun _ : Fin 1 ↦ ((2 ^ k : ℕ) : ℝ))).card ≤ Fintype.card (Fin 1 ≃ Fin 1) :=
      Finset.card_le_univ _
    have hcard1 : Fintype.card (Fin 1 ≃ Fin 1) = 1 := by simp
    omega
  rw [hZcard]
  simp only [Nat.cast_one, Real.logb_one, add_zero, mul_one, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Nat.sub_zero, Nat.cast_pow, Nat.cast_ofNat]
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have hK : K ≤ (Nat.ceil (max K 0) : ℝ) := (le_max_left K 0).trans (Nat.le_ceil _)
  have hk_eq : (k : ℝ) = (Nat.ceil (max K 0) : ℝ) + 1 := by exact_mod_cast rfl
  linarith

/-- Core exact combinatorial bound for Repaired Lemma `\ref{lemm:intervals_to_linearizations}`
(`main.tex:434-446`): for `n` integer intervals `[a_i, b_i] ⊆ [c, c + n]` with `a_i < b_i`,
`(∏ i, (b i - a i)) * n! ≤ |Z| * n^n`. -/
theorem prod_mul_factorial_le_card_mul_pow {n : ℕ} {a b : Fin n → ℕ}
    (hab : ∀ i, a i < b i) {c : ℕ} (hlo : ∀ i, c ≤ a i) (hhi : ∀ i, b i ≤ c + n) :
    (∏ i : Fin n, (b i - a i)) * Nat.factorial n ≤
      (finIntervalLinearizations (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ))).card * n ^ n := by
  classical
  cases n with
  | zero =>
    set Z0 := finIntervalLinearizations (fun i : Fin 0 ↦ (a i : ℝ)) (fun i : Fin 0 ↦ (b i : ℝ))
    have hZ : Z0.card = 1 := by
      have hne := finIntervalLinearizations_nonempty (a := fun i : Fin 0 ↦ (a i : ℝ))
        (b := fun i : Fin 0 ↦ (b i : ℝ)) (fun i ↦ i.elim0)
      have hpos : 1 ≤ Z0.card := Finset.card_pos.mpr hne
      have hle : Z0.card ≤ Fintype.card (Fin 0 ≃ Fin 0) := Finset.card_le_univ _
      have hc : Fintype.card (Fin 0 ≃ Fin 0) = 1 := by simp
      omega
    simp [Z0, hZ]
  | succ m =>
    let n := m + 1
    let a' : Fin n → ℕ := fun i ↦ a i - c
    let b' : Fin n → ℕ := fun i ↦ b i - c
    have ha'b' : ∀ i, a' i < b' i := fun i ↦ by
      dsimp only [a', b']; have h1 := hlo i; have h2 := hab i; omega
    have hb'_le : ∀ i, b' i ≤ n := fun i ↦ by
      dsimp only [b']; have h1 := hhi i; omega
    have hdiff : ∀ i, b' i - a' i = b i - a i := fun i ↦ by
      dsimp only [a', b']; have h1 := hlo i; have h2 := hab i; omega
    set Z := finIntervalLinearizations (fun i : Fin n ↦ (a i : ℝ)) (fun i : Fin n ↦ (b i : ℝ))
    have hgrid : ∀ N : ℕ, 1 ≤ N →
        (∏ i : Fin n, (b i - a i)) * Nat.factorial n * N ^ n ≤
          Z.card * n ^ n * N ^ n + (Nat.factorial n * (n * n) * n ^ m) * N ^ m := by
      intro N hN
      let S_i : Fin n → Finset (Fin (n * N)) := fun i ↦
        Finset.univ.filter fun x : Fin (n * N) ↦ a' i * N ≤ x.1 ∧ x.1 < b' i * N
      have hSi_card : ∀ i, (S_i i).card = (b i - a i) * N := by
        intro i
        have hbiN : b' i * N ≤ n * N := Nat.mul_le_mul_right N (hb'_le i)
        have hcard_bij : (S_i i).card = (Finset.Ico (a' i * N) (b' i * N)).card := by
          refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
          · intro x hx
            simp only [S_i, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact Finset.mem_Ico.mpr hx
          · intro x _ y _ hxy; exact Fin.ext hxy
          · intro y hy
            rw [Finset.mem_Ico] at hy
            refine ⟨⟨y, lt_of_lt_of_le hy.2 hbiN⟩, ?_, rfl⟩
            simp [S_i, hy.1, hy.2]
        rw [hcard_bij, Nat.card_Ico, ← Nat.sub_mul, hdiff i]
      let B : Finset (Fin n → Fin (n * N)) := Fintype.piFinset S_i
      have hB_card : B.card = (∏ i : Fin n, (b i - a i)) * N ^ n := by
        rw [Fintype.card_piFinset]
        simp only [hSi_card, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      let B_inj : Finset (Fin n → Fin (n * N)) := B.filter Function.Injective
      let B_noninj : Finset (Fin n → Fin (n * N)) := B.filter (fun x ↦ ¬ Function.Injective x)
      have hB_split : B.card = B_inj.card + B_noninj.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext x
          simp only [B_inj, B_noninj, Finset.mem_union, Finset.mem_filter]
          tauto
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [B_inj, B_noninj, Finset.mem_filter] at hx1 hx2
          exact hx2.2 hx1.2
      have hnoninj_le : B_noninj.card ≤ (n * n) * (n * N) ^ m := by
        let bad (p : Fin n × Fin n) : Finset (Fin n → Fin (n * N)) :=
          Finset.univ.filter fun x ↦ p.1 ≠ p.2 ∧ x p.1 = x p.2
        have hsub : B_noninj ⊆ (Finset.univ : Finset (Fin n × Fin n)).biUnion bad := by
          intro x hx
          simp only [B_noninj, Finset.mem_filter] at hx
          have hnot := hx.2
          rw [Function.Injective] at hnot
          push Not at hnot
          obtain ⟨i, j, hij, hne⟩ := hnot
          exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hij⟩⟩
        have hbad_le : ∀ p : Fin n × Fin n, (bad p).card ≤ (n * N) ^ m := by
          intro ⟨i, j⟩
          by_cases hij : i = j
          · have hempty : bad (i, j) = ∅ := by
              ext x; simp [bad, hij]
            rw [hempty, Finset.card_empty]; exact Nat.zero_le _
          · have hcard_sub : Fintype.card {k : Fin n // k ≠ j} = m := by
              rw [Fintype.card_subtype]
              have hfilt : (Finset.univ.filter fun k : Fin n ↦ k ≠ j) = Finset.univ.erase j := by
                ext k; simp
              rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
                Fintype.card_fin]
              omega
            have hle_fn : (bad (i, j)).card ≤
                Fintype.card ({k : Fin n // k ≠ j} → Fin (n * N)) := by
              refine Finset.card_le_card_of_injOn
                (fun x k ↦ x k.1) (fun _ _ ↦ Finset.mem_univ _) ?_
              intro x hx y hy hxy
              simp only [Finset.mem_coe, bad, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
              ext k
              by_cases hkj : k = j
              · subst k
                rw [← hx.2, ← hy.2]
                exact congrArg Fin.val (congrFun hxy ⟨i, hij⟩)
              · exact congrArg Fin.val (congrFun hxy ⟨k, hkj⟩)
            rw [Fintype.card_fun, Fintype.card_fin, hcard_sub] at hle_fn
            exact hle_fn
        calc B_noninj.card
            ≤ ((Finset.univ : Finset (Fin n × Fin n)).biUnion bad).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ p : Fin n × Fin n, (bad p).card := Finset.card_biUnion_le
          _ ≤ ∑ _p : Fin n × Fin n, (n * N) ^ m := Finset.sum_le_sum fun p _ ↦ hbad_le p
          _ = (n * n) * (n * N) ^ m := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                smul_eq_mul]
      have hsort_of_inj : ∀ x ∈ B_inj,
          ∃ L : Fin n ≃ Fin n, L ∈ Z ∧ StrictMono (fun k ↦ (x (L k)).1) := by
        intro x hx
        simp only [B_inj, B, Finset.mem_filter, Fintype.mem_piFinset] at hx
        have hfx_inj : Function.Injective (fun i : Fin n ↦ ((x i).1 : ℝ)) := fun i j hij ↦ by
          have hij' : ((x i).1 : ℝ) = ((x j).1 : ℝ) := hij
          exact hx.2 (Fin.ext (by exact_mod_cast hij'))
        obtain ⟨L, hLmono⟩ := exists_sort_fin hfx_inj
        have hL_in_Z : L ∈ Z := by
          rw [mem_finIntervalLinearizations_iff]
          refine ⟨fun i ↦ (c : ℝ) + ((x i).1 : ℝ) / (N : ℝ), fun i ↦ ?_, fun i j hij ↦ ?_⟩
          · have hxi := hx.1 i
            simp only [S_i, Finset.mem_filter, Finset.mem_univ, true_and] at hxi
            have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
            have hlo_r : ((a' i : ℝ) * (N : ℝ)) ≤ ((x i).1 : ℝ) := by exact_mod_cast hxi.1
            have hhi_r : ((x i).1 : ℝ) < ((b' i : ℝ) * (N : ℝ)) := by exact_mod_cast hxi.2
            have hlo_div : (a' i : ℝ) ≤ ((x i).1 : ℝ) / (N : ℝ) :=
              (le_div_iff₀ hNpos).mpr hlo_r
            have hhi_div : ((x i).1 : ℝ) / (N : ℝ) ≤ (b' i : ℝ) :=
              (div_le_iff₀ hNpos).mpr hhi_r.le
            have ha_eq : (a i : ℝ) = (c : ℝ) + (a' i : ℝ) := by
              have h1 := hlo i; exact_mod_cast (by dsimp only [a']; omega : a i = c + a' i)
            have hb_eq : (b i : ℝ) = (c : ℝ) + (b' i : ℝ) := by
              have h1 := hlo i; have h2 := hab i
              exact_mod_cast (by dsimp only [b']; omega : b i = c + b' i)
            constructor <;> linarith
          · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
            have hlt : ((x (L i)).1 : ℝ) < ((x (L j)).1 : ℝ) := hLmono hij
            have hdiv : ((x (L i)).1 : ℝ) / (N : ℝ) < ((x (L j)).1 : ℝ) / (N : ℝ) :=
              div_lt_div_of_pos_right hlt hNpos
            linarith
        exact ⟨L, hL_in_Z, fun i j hij ↦ by
          have hlt : ((x (L i)).1 : ℝ) < ((x (L j)).1 : ℝ) := hLmono hij
          exact_mod_cast hlt⟩
      let sortMap : (Fin n → Fin (n * N)) → Fin n ≃ Fin n := fun x ↦
        if hx : x ∈ B_inj then Classical.choose (hsort_of_inj x hx) else Equiv.refl _
      have hsortMap_mem : ∀ x ∈ B_inj, sortMap x ∈ Z := fun x hx ↦ by
        simp only [sortMap, hx, ↓reduceDIte]
        exact (Classical.choose_spec (hsort_of_inj x hx)).1
      have hsortMap_mono : ∀ x ∈ B_inj, StrictMono (fun k ↦ (x (sortMap x k)).1) := fun x hx ↦ by
        simp only [sortMap, hx, ↓reduceDIte]
        exact (Classical.choose_spec (hsort_of_inj x hx)).2
      have hfiber_le : ∀ L ∈ Z,
          (B_inj.filter fun x ↦ sortMap x = L).card ≤ Nat.choose (n * N) n := by
        intro L _
        have hle_pc : (B_inj.filter fun x ↦ sortMap x = L).card ≤
            ((Finset.univ : Finset (Fin (n * N))).powersetCard n).card := by
          refine Finset.card_le_card_of_injOn (fun x ↦ Finset.univ.image x) ?_ ?_
          · intro x hx
            simp only [Finset.mem_coe, Finset.mem_filter] at hx ⊢
            have hx_inj : Function.Injective x := (Finset.mem_filter.mp hx.1).2
            rw [Finset.mem_powersetCard]
            refine ⟨Finset.subset_univ _, ?_⟩
            rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
          · intro x hx y hy hxy
            simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
            dsimp only at hxy
            have hmx : StrictMono (fun k ↦ (x (L k)).1) := by
              rw [← hx.2]; exact hsortMap_mono x hx.1
            have hmy : StrictMono (fun k ↦ (y (L k)).1) := by
              rw [← hy.2]; exact hsortMap_mono y hy.1
            have hmx_fin : StrictMono (fun k ↦ x (L k)) := fun a b hab ↦ hmx hab
            have hmy_fin : StrictMono (fun k ↦ y (L k)) := fun a b hab ↦ hmy hab
            have hrange : Set.range (fun k ↦ x (L k)) = Set.range (fun k ↦ y (L k)) := by
              ext z
              constructor
              · rintro ⟨k, rfl⟩
                have hz : x (L k) ∈ Finset.univ.image x :=
                  Finset.mem_image.mpr ⟨L k, Finset.mem_univ _, rfl⟩
                rw [hxy] at hz
                obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
                exact ⟨L.symm i, by simpa using hi⟩
              · rintro ⟨k, rfl⟩
                have hz : y (L k) ∈ Finset.univ.image y :=
                  Finset.mem_image.mpr ⟨L k, Finset.mem_univ _, rfl⟩
                rw [← hxy] at hz
                obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
                exact ⟨L.symm i, by simpa using hi⟩
            have heq_comp : ∀ k : Fin n, x (L k) = y (L k) := by
              intro k
              have hle_both : ∀ {f g : Fin n → Fin (n * N)}, StrictMono f → StrictMono g →
                  Set.range f = Set.range g → ∀ k : Fin n, f k ≤ g k := by
                intro f g hf hg hrg ⟨k, hk⟩
                induction k with
                | zero =>
                  have hg0 : g ⟨0, hk⟩ ∈ Set.range f := hrg ▸ ⟨⟨0, hk⟩, rfl⟩
                  obtain ⟨j, hj⟩ := hg0
                  rw [← hj]
                  exact hf.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
                | succ r ih =>
                  have hprev : f ⟨r, Nat.lt_of_succ_lt hk⟩ ≤ g ⟨r, Nat.lt_of_succ_lt hk⟩ :=
                    ih (Nat.lt_of_succ_lt hk)
                  have hlt : f ⟨r, Nat.lt_of_succ_lt hk⟩ < g ⟨r + 1, hk⟩ :=
                    lt_of_le_of_lt hprev (hg (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r)))
                  have hgr : g ⟨r + 1, hk⟩ ∈ Set.range f := hrg ▸ ⟨⟨r + 1, hk⟩, rfl⟩
                  obtain ⟨j, hj⟩ := hgr
                  have hjgt : r < j.1 := by
                    by_contra hle'
                    have hfj : f j ≤ f ⟨r, Nat.lt_of_succ_lt hk⟩ :=
                      hf.monotone (Fin.mk_le_mk.mpr (by omega))
                    rw [hj] at hfj
                    exact (not_le_of_gt hlt) hfj
                  rw [← hj]
                  exact hf.monotone (Fin.mk_le_mk.mpr (by omega))
              exact le_antisymm (hle_both hmx_fin hmy_fin hrange k)
                (hle_both hmy_fin hmx_fin hrange.symm k)
            funext i
            have := heq_comp (L.symm i)
            simpa using this
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hle_pc
        exact hle_pc
      have hinj_le : B_inj.card ≤ Z.card * Nat.choose (n * N) n := by
        have hsum : B_inj.card = ∑ L ∈ Z, (B_inj.filter fun x ↦ sortMap x = L).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext x
            simp only [Finset.mem_biUnion, Finset.mem_filter]
            exact ⟨fun hx ↦ ⟨sortMap x, hsortMap_mem x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
          · intro L₁ _ L₂ _ hne
            simp only [Function.onFun, Finset.disjoint_left]
            intro x hx1 hx2
            simp only [Finset.mem_filter] at hx1 hx2
            exact hne (hx1.2.symm.trans hx2.2)
        rw [hsum]
        calc ∑ L ∈ Z, (B_inj.filter fun x ↦ sortMap x = L).card
            ≤ ∑ _L ∈ Z, Nat.choose (n * N) n := Finset.sum_le_sum fun L hL ↦ hfiber_le L hL
          _ = Z.card * Nat.choose (n * N) n := by rw [Finset.sum_const, smul_eq_mul]
      have hch : Nat.choose (n * N) n * Nat.factorial n ≤ (n * N) ^ n := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow (n * N) n
      have h1 : B_inj.card * Nat.factorial n ≤ Z.card * (n * N) ^ n := by
        calc B_inj.card * Nat.factorial n
            ≤ Z.card * Nat.choose (n * N) n * Nat.factorial n :=
              Nat.mul_le_mul_right _ hinj_le
          _ = Z.card * (Nat.choose (n * N) n * Nat.factorial n) := by ring
          _ ≤ Z.card * (n * N) ^ n := Nat.mul_le_mul_left _ hch
      have h2 : B_noninj.card * Nat.factorial n ≤ Nat.factorial n * (n * n) * (n * N) ^ m := by
        calc B_noninj.card * Nat.factorial n
            ≤ (n * n) * (n * N) ^ m * Nat.factorial n := Nat.mul_le_mul_right _ hnoninj_le
          _ = Nat.factorial n * (n * n) * (n * N) ^ m := by ring
      have htot : B.card * Nat.factorial n ≤
          Z.card * (n * N) ^ n + Nat.factorial n * (n * n) * (n * N) ^ m := by
        rw [hB_split, add_mul]
        exact Nat.add_le_add h1 h2
      rw [hB_card, mul_pow, mul_pow] at htot
      calc (∏ i : Fin n, (b i - a i)) * Nat.factorial n * N ^ n
          = (∏ i : Fin n, (b i - a i)) * N ^ n * Nat.factorial n := by ring
        _ ≤ Z.card * (n ^ n * N ^ n) + Nat.factorial n * (n * n) * (n ^ m * N ^ m) := htot
        _ = Z.card * n ^ n * N ^ n + (Nat.factorial n * (n * n) * n ^ m) * N ^ m := by ring
    set LHS := (∏ i : Fin n, (b i - a i)) * Nat.factorial n
    set RHS := Z.card * n ^ n
    set E := Nat.factorial n * (n * n) * n ^ m
    by_contra hgt
    have hge : RHS + 1 ≤ LHS := by omega
    let N := E + 1
    have hN : 1 ≤ N := by omega
    have hgN := hgrid N hN
    have hNm_pos : 0 < N ^ m := pow_pos (by omega) m
    have hNn : N ^ n = N * N ^ m := by
      change N ^ (m + 1) = N * N ^ m
      rw [pow_succ, mul_comm]
    rw [hNn] at hgN
    have hfac : LHS * N * N ^ m ≤ (RHS * N + E) * N ^ m := by
      calc LHS * N * N ^ m = LHS * (N * N ^ m) := by ring
        _ ≤ RHS * (N * N ^ m) + E * N ^ m := hgN
        _ = (RHS * N + E) * N ^ m := by ring
    have hcancel : LHS * N ≤ RHS * N + E := Nat.le_of_mul_le_mul_right hfac hNm_pos
    have hstep : (RHS + 1) * N ≤ LHS * N := Nat.mul_le_mul_right N hge
    have : RHS * N + (E + 1) ≤ RHS * N + E := by
      calc RHS * N + (E + 1) = (RHS + 1) * N := by dsimp only [N]; ring
        _ ≤ LHS * N := hstep
        _ ≤ RHS * N + E := hcancel
    omega

/-- Elementary single-term exponential bound: `n^n / n! ≤ exp n`. -/
private theorem pow_div_factorial_le_exp (n : ℕ) :
    (n : ℝ) ^ n / (Nat.factorial n : ℝ) ≤ Real.exp (n : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1)
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  have hsingle : (n : ℝ) ^ n / (Nat.factorial n : ℝ) ≤
      ∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ k / (Nat.factorial k : ℝ) :=
    Finset.single_le_sum (f := fun k ↦ (n : ℝ) ^ k / (Nat.factorial k : ℝ))
      (fun k _ ↦ by positivity) hmem
  exact hsingle.trans hsum

/-- Repaired Lemma `\ref{lemm:intervals_to_linearizations}` (`main.tex:434-446`):
for `n` integer intervals `[a_i, b_i] ⊆ [c, c + n]` with `a_i < b_i`:
1. `∏ (b_i - a_i) ≤ |Z| * exp n`,
2. `∑ log (b_i - a_i) ≤ n + log |Z|`,
3. `∑ log₂ (b_i - a_i) ≤ n * log₂ e + log₂ |Z|`. -/
theorem intervals_to_linearizations_repaired {n : ℕ} {a b : Fin n → ℕ}
    (hab : ∀ i, a i < b i) {c : ℕ} (hlo : ∀ i, c ≤ a i) (hhi : ∀ i, b i ≤ c + n) :
    let Z := intervalLinearizations (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ))
    ((∏ i : Fin n, (b i - a i) : ℕ) : ℝ) ≤ (Z.card : ℝ) * Real.exp (n : ℝ) ∧
    ∑ i : Fin n, Real.log ((b i - a i : ℕ) : ℝ) ≤ (n : ℝ) + Real.log (Z.card : ℝ) ∧
    ∑ i : Fin n, Real.logb 2 ((b i - a i : ℕ) : ℝ) ≤
      (n : ℝ) * Real.logb 2 (Real.exp 1) + Real.logb 2 (Z.card : ℝ) := by
  set Z := intervalLinearizations (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ))
  have hZeq : (finIntervalLinearizations (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ))).card = Z.card :=
    card_finIntervalLinearizations_eq _ _
  have hZpos_nat : 0 < Z.card :=
    Finset.card_pos.mpr (intervalLinearizations_nonempty fun i ↦ by exact_mod_cast hab i)
  have hZpos : (0 : ℝ) < (Z.card : ℝ) := by exact_mod_cast hZpos_nat
  have hcore_nat := prod_mul_factorial_le_card_mul_pow hab hlo hhi
  rw [hZeq] at hcore_nat
  have hcore_real : ((∏ i : Fin n, (b i - a i) : ℕ) : ℝ) * (Nat.factorial n : ℝ) ≤
      (Z.card : ℝ) * (n : ℝ) ^ n := by exact_mod_cast hcore_nat
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  have hprod_le : ((∏ i : Fin n, (b i - a i) : ℕ) : ℝ) ≤ (Z.card : ℝ) * Real.exp (n : ℝ) := by
    calc ((∏ i : Fin n, (b i - a i) : ℕ) : ℝ)
        ≤ ((Z.card : ℝ) * (n : ℝ) ^ n) / (Nat.factorial n : ℝ) :=
          (le_div_iff₀ hfac_pos).mpr hcore_real
      _ = (Z.card : ℝ) * ((n : ℝ) ^ n / (Nat.factorial n : ℝ)) := by ring
      _ ≤ (Z.card : ℝ) * Real.exp (n : ℝ) :=
          mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp n) hZpos.le
  have hterm_pos : ∀ i : Fin n, (0 : ℝ) < ((b i - a i : ℕ) : ℝ) := fun i ↦ by
    have := hab i; exact_mod_cast (by omega : 0 < b i - a i)
  have hprod_pos : (0 : ℝ) < ((∏ i : Fin n, (b i - a i) : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    exact Finset.prod_pos fun i _ ↦ hterm_pos i
  have hlog_eq : ∑ i : Fin n, Real.log ((b i - a i : ℕ) : ℝ) =
      Real.log ((∏ i : Fin n, (b i - a i) : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod (fun i _ ↦ ne_of_gt (hterm_pos i))]
  have hlog_le : ∑ i : Fin n, Real.log ((b i - a i : ℕ) : ℝ) ≤
      (n : ℝ) + Real.log (Z.card : ℝ) := by
    rw [hlog_eq]
    calc Real.log ((∏ i : Fin n, (b i - a i) : ℕ) : ℝ)
        ≤ Real.log ((Z.card : ℝ) * Real.exp (n : ℝ)) :=
          Real.log_le_log hprod_pos hprod_le
      _ = Real.log (Z.card : ℝ) + Real.log (Real.exp (n : ℝ)) :=
          Real.log_mul (ne_of_gt hZpos) (ne_of_gt (Real.exp_pos _))
      _ = (n : ℝ) + Real.log (Z.card : ℝ) := by rw [Real.log_exp]; ring
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_le : ∑ i : Fin n, Real.logb 2 ((b i - a i : ℕ) : ℝ) ≤
      (n : ℝ) * Real.logb 2 (Real.exp 1) + Real.logb 2 (Z.card : ℝ) := by
    have hsum_logb : ∑ i : Fin n, Real.logb 2 ((b i - a i : ℕ) : ℝ) =
        (∑ i : Fin n, Real.log ((b i - a i : ℕ) : ℝ)) / Real.log 2 := by
      simp only [Real.logb, Finset.sum_div]
    rw [hsum_logb, Real.logb, Real.log_exp, Real.logb]
    calc (∑ i : Fin n, Real.log ((b i - a i : ℕ) : ℝ)) / Real.log 2
        ≤ ((n : ℝ) + Real.log (Z.card : ℝ)) / Real.log 2 :=
          div_le_div_of_nonneg_right hlog_le hlog2_pos.le
      _ = (n : ℝ) * (1 / Real.log 2) + Real.log (Z.card : ℝ) / Real.log 2 := by ring
  exact ⟨hprod_le, hlog_le, hlogb_le⟩

end IntervalsToLinearizations

end Papers.arxiv_2504_17327

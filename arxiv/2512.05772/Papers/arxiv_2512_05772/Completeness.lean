module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariami Gamsakhurdia, Matthias Baaz, Anela
   Lolic, "Skolemization and Decidability of the Bernays-Schoenfinkel Class in Goedel Logics",
   arXiv:2512.05772, https://arxiv.org/abs/2512.05772. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05772.HilbertSoundness
public import Papers.arxiv_2512_05772.HenkinChain
public import Papers.arxiv_2512_05772.ModelTransfer
public import Papers.arxiv_2512_05772.PrelimProps
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Completeness and Recursive Enumerability for `G∞`, `G₀`, and Finite `G_m`

This module combines the countable Lindenbaum chain (`exists_lindenbaum_chain`) with a unified
ground-term Truth Lemma (`exists_termModel_of_embed`) and countermodel transfer
(`exists_countermodel_perfect_zero`, `exists_countermodel_perfect_iso0`) to prove completeness
and recursive enumerability for all three r.e. families of the Baaz–Preining–Zach theorem
(`main.tex:663-669`).

## Main results

- `gProv_std_complete_perfect_zero`: completeness of `G∞` for every Gödel set `V` containing a
  perfect subset `P` with `0 ∈ P`.
- `goedelLogic_eq_VStd_of_uncountable_nhds_zero`: `G_V = G_[0,1]` whenever every neighborhood of
  `0` in `V` is uncountable.
- `gProv_iso0_complete`: completeness of `G₀` for every uncountable Gödel set `V` with `0`
  isolated.
- `gProv_fin_complete`: completeness of `G_m` (`2 ≤ m`) for `VFin m hm`.
- `rePred_valid_of_finite`: `Valid V` is r.e. for every finite Gödel set `V`.
- `rePred_valid_of_uncountable_zero_isolated`: `Valid V` is r.e. when `V` is uncountable and `0`
  is isolated in `V`.
- `rePred_valid_of_uncountable_nhds_zero`: `Valid V` is r.e. when every neighborhood of `0` in `V`
  is uncountable.
-/

public section

namespace Papers.arxiv_2512_05772

open FirstOrder FirstOrder.Language Topology

/-! ### Ground-term instantiation and unified Truth Lemma -/

private def groundTerm0 : GroundTerm := ⟨.func 0 [], RawGTerm.varBound_func_nil 0⟩

local instance instNonemptyGroundTerm : Nonempty GroundTerm := ⟨groundTerm0⟩

section TermModel

private def instTerm (xs : List RawGTerm) : RawGTerm → RawGTerm
  | .var i => if h : i < xs.length then xs[i] else .var (i - xs.length)
  | .func f args => .func f (args.map (instTerm xs))
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_›
  simp only [RawGTerm.func.sizeOf_spec]; omega

private theorem instTerm_var (xs : List RawGTerm) (i : ℕ) :
    instTerm xs (.var i) = if h : i < xs.length then xs[i] else .var (i - xs.length) := by
  rw [instTerm]

private theorem instTerm_func (xs : List RawGTerm) (f : ℕ) (args : List RawGTerm) :
    instTerm xs (.func f args) = .func f (args.map (instTerm xs)) := by
  rw [instTerm]

private theorem instTerm_nil : ∀ t : RawGTerm, instTerm [] t = t
  | .var i => by simp [instTerm_var]
  | .func f args => by
    rw [instTerm_func]
    congr 1
    simpa using List.map_congr_left (f := instTerm []) (g := id) fun u _ ↦ instTerm_nil u
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_›
  simp only [RawGTerm.func.sizeOf_spec]; omega

private theorem varBound_instTerm {xs : List RawGTerm} (hxs : ∀ u ∈ xs, u.varBound = 0) :
    ∀ t : RawGTerm, (instTerm xs t).varBound ≤ t.varBound - xs.length
  | .var i => by
    rw [instTerm_var]
    split_ifs with hi
    · rw [hxs _ (List.getElem_mem hi)]; exact Nat.zero_le _
    · simp only [RawGTerm.varBound_var]; omega
  | .func f args => by
    rw [instTerm_func, RawGTerm.varBound_func, RawGTerm.varBound_func]
    have hfold : ∀ (l : List RawGTerm),
        (∀ u ∈ l, (instTerm xs u).varBound ≤ u.varBound - xs.length) →
        (l.map (instTerm xs)).foldr (fun x acc ↦ max x.varBound acc) 0 ≤
          l.foldr (fun x acc ↦ max x.varBound acc) 0 - xs.length := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a rest ih =>
        intro h
        simp only [List.map_cons, List.foldr_cons]
        have h1 := h a (by simp)
        have h2 := ih fun u hu ↦ h u (by simp [hu])
        omega
    exact hfold args fun u _ ↦ varBound_instTerm hxs u
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_›
  simp only [RawGTerm.func.sizeOf_spec]; omega

private theorem substTermVar0_of_varBound_zero (w : RawGTerm) :
    ∀ {u : RawGTerm}, u.varBound = 0 → substTermVar0 w u = u
  | .var i, hu => by simp at hu
  | .func f args, hu => by
    rw [substTermVar0_func]
    congr 1
    have hmap : args.map (substTermVar0 w) = args.map id :=
      List.map_congr_left fun u hu_mem ↦
        substTermVar0_of_varBound_zero w
          (Nat.eq_zero_of_le_zero (hu ▸ RawGTerm.mem_le_varBound_func hu_mem))
    simpa using hmap
termination_by u => sizeOf u
decreasing_by
  have := List.sizeOf_lt_of_mem hu_mem
  simp only [RawGTerm.func.sizeOf_spec]; omega

private theorem substTermVar0_instTerm {xs : List RawGTerm} (hxs : ∀ u ∈ xs, u.varBound = 0)
    (w : RawGTerm) :
    ∀ t : RawGTerm, substTermVar0 w (instTerm xs t) = instTerm (xs ++ [w]) t
  | .var i => by
    rw [instTerm_var, instTerm_var]
    by_cases hi : i < xs.length
    · have hi' : i < (xs ++ [w]).length := by simp; omega
      simp only [hi, hi', ↓reduceDIte, List.getElem_append_left hi]
      exact substTermVar0_of_varBound_zero w (hxs _ (List.getElem_mem hi))
    · simp only [hi, ↓reduceDIte]
      by_cases heq : i = xs.length
      · subst heq
        have hi' : xs.length < (xs ++ [w]).length := by simp
        simp only [hi', ↓reduceDIte, Nat.sub_self, substTermVar0_zero]
        simp
      · have hgt : xs.length < i := by omega
        have hi' : ¬i < (xs ++ [w]).length := by simp; omega
        simp only [hi', ↓reduceDIte]
        have hsub : i - xs.length = (i - (xs.length + 1)) + 1 := by omega
        rw [hsub, substTermVar0_succ]
        simp [List.length_append]
  | .func f args => by
    rw [instTerm_func, substTermVar0_func, instTerm_func, List.map_map]
    congr 1
    exact List.map_congr_left fun u _ ↦ substTermVar0_instTerm hxs w u
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_›
  simp only [RawGTerm.func.sizeOf_spec]; omega

private def instFormula (xs : List RawGTerm) : RawGFormula → RawGFormula
  | .bot => .bot
  | .rel R args => .rel R (args.map (instTerm xs))
  | .and φ ψ => .and (instFormula xs φ) (instFormula xs ψ)
  | .or φ ψ => .or (instFormula xs φ) (instFormula xs ψ)
  | .imp φ ψ => .imp (instFormula xs φ) (instFormula xs ψ)
  | .all φ => .all (instFormula xs φ)
  | .ex φ => .ex (instFormula xs φ)

private theorem instFormula_nil : ∀ φ : RawGFormula, instFormula [] φ = φ
  | .bot => rfl
  | .rel R args => by
    simp only [instFormula]
    congr 1
    simpa using List.map_congr_left (f := instTerm []) (g := id) fun u _ ↦ instTerm_nil u
  | .and φ ψ => by simp [instFormula, instFormula_nil φ, instFormula_nil ψ]
  | .or φ ψ => by simp [instFormula, instFormula_nil φ, instFormula_nil ψ]
  | .imp φ ψ => by simp [instFormula, instFormula_nil φ, instFormula_nil ψ]
  | .all φ => by simp [instFormula, instFormula_nil φ]
  | .ex φ => by simp [instFormula, instFormula_nil φ]

private theorem varBound_instFormula {xs : List RawGTerm} (hxs : ∀ u ∈ xs, u.varBound = 0) :
    ∀ φ : RawGFormula, (instFormula xs φ).varBound ≤ φ.varBound - xs.length
  | .bot => by simp [instFormula]
  | .rel R args => by
    simp only [instFormula, RawGFormula.varBound_rel]
    have hfold : ∀ l : List RawGTerm,
        (l.map (instTerm xs)).foldr (fun x acc ↦ max x.varBound acc) 0 ≤
          l.foldr (fun x acc ↦ max x.varBound acc) 0 - xs.length := by
      intro l
      induction l with
      | nil => simp
      | cons a rest ih =>
        simp only [List.map_cons, List.foldr_cons]
        have h1 := varBound_instTerm hxs a
        omega
    exact hfold args
  | .and φ ψ => by
    have h1 := varBound_instFormula hxs φ
    have h2 := varBound_instFormula hxs ψ
    simp [instFormula]; omega
  | .or φ ψ => by
    have h1 := varBound_instFormula hxs φ
    have h2 := varBound_instFormula hxs ψ
    simp [instFormula]; omega
  | .imp φ ψ => by
    have h1 := varBound_instFormula hxs φ
    have h2 := varBound_instFormula hxs ψ
    simp [instFormula]; omega
  | .all φ => by
    have h1 := varBound_instFormula hxs φ
    simp [instFormula]; omega
  | .ex φ => by
    have h1 := varBound_instFormula hxs φ
    simp [instFormula]; omega

private theorem substVar0_instFormula {xs : List RawGTerm} (hxs : ∀ u ∈ xs, u.varBound = 0)
    (w : RawGTerm) :
    ∀ φ : RawGFormula, substVar0 w (instFormula xs φ) = instFormula (xs ++ [w]) φ
  | .bot => by simp [instFormula]
  | .rel R args => by
    simp only [instFormula, substVar0_rel, List.map_map]
    congr 1
    exact List.map_congr_left fun u _ ↦ substTermVar0_instTerm hxs w u
  | .and φ ψ => by
    simp [instFormula, substVar0_instFormula hxs w φ, substVar0_instFormula hxs w ψ]
  | .or φ ψ => by
    simp [instFormula, substVar0_instFormula hxs w φ, substVar0_instFormula hxs w ψ]
  | .imp φ ψ => by
    simp [instFormula, substVar0_instFormula hxs w φ, substVar0_instFormula hxs w ψ]
  | .all φ => by simp [instFormula, substVar0_instFormula hxs w φ]
  | .ex φ => by simp [instFormula, substVar0_instFormula hxs w φ]

private theorem varBound_list_ofFn_ground {d : ℕ} (xs : Fin d → GroundTerm) :
    ∀ u ∈ List.ofFn (fun i : Fin d ↦ (xs i).1), u.varBound = 0 := by
  intro u hu
  rcases List.mem_ofFn.mp hu with ⟨i, rfl⟩
  exact (xs i).2

private theorem varBound_func_ofFn_ground {d : ℕ} (f : ℕ) (xs : Fin d → GroundTerm) :
    (RawGTerm.func f (List.ofFn fun i : Fin d ↦ (xs i).1)).varBound = 0 := by
  rw [RawGTerm.varBound_func]
  have hfold : ∀ l : List RawGTerm, (∀ u ∈ l, u.varBound = 0) →
      l.foldr (fun x acc ↦ max x.varBound acc) 0 = 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a rest ih =>
      intro h
      simp [h a List.mem_cons_self, ih (fun u hu ↦ h u (List.mem_cons_of_mem a hu))]
  exact hfold _ (varBound_list_ofFn_ground xs)

private theorem varBound_rel_ofFn_ground {d : ℕ} (R : ℕ) (xs : Fin d → GroundTerm) :
    (RawGFormula.rel R (List.ofFn fun i : Fin d ↦ (xs i).1)).varBound = 0 := by
  rw [RawGFormula.varBound_rel]
  have hfold : ∀ l : List RawGTerm, (∀ u ∈ l, u.varBound = 0) →
      l.foldr (fun x acc ↦ max x.varBound acc) 0 = 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a rest ih =>
      intro h
      simp [h a List.mem_cons_self, ih (fun u hu ↦ h u (List.mem_cons_of_mem a hu))]
  exact hfold _ (varBound_list_ofFn_ground xs)

private theorem list_ofFn_snoc {α : Type*} {d : ℕ} (f : Fin d → α) (a : α) :
    List.ofFn (Fin.snoc (α := fun _ ↦ α) f a) = List.ofFn f ++ [a] := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [List.length_ofFn] at hi₁
    rw [List.getElem_ofFn]
    by_cases hid : i < d
    · rw [List.getElem_append_left (by simpa using hid), List.getElem_ofFn]
      have hcast : (⟨i, hi₁⟩ : Fin (d + 1)) = (⟨i, hid⟩ : Fin d).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc]
    · have hieq : i = d := by omega
      subst hieq
      have hlast : (⟨i, hi₁⟩ : Fin (i + 1)) = Fin.last i := rfl
      rw [hlast, Fin.snoc_last, List.getElem_append_right (by simp)]
      simp

private theorem list_ofFn_snoc_val {d : ℕ} (xs : Fin d → GroundTerm) (u : GroundTerm) :
    (List.ofFn fun i : Fin (d + 1) ↦ (Fin.snoc (α := fun _ ↦ GroundTerm) xs u i).1) =
      (List.ofFn fun i : Fin d ↦ (xs i).1) ++ [u.1] := by
  have h := list_ofFn_snoc (fun i ↦ (xs i).1) u.1
  convert h using 2
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [Fin.snoc_last]
  · simp [Fin.snoc_castSucc]

private theorem exists_termModel_of_embed
    {Q : Type} [LinearOrder Q] [OrderBot Q] [OrderTop Q]
    (mk : RawSent → Q)
    (hbot : mk ⟨.bot, RawGFormula.varBound_bot⟩ = ⊥)
    (hand : ∀ a b : RawSent, mk ⟨.and a.1 b.1, by simp [a.2, b.2]⟩ = min (mk a) (mk b))
    (hor : ∀ a b : RawSent, mk ⟨.or a.1 b.1, by simp [a.2, b.2]⟩ = max (mk a) (mk b))
    (himp : ∀ a b : RawSent, mk ⟨.imp a.1 b.1, by simp [a.2, b.2]⟩ =
      if mk a ≤ mk b then ⊤ else mk b)
    (hall : ∀ (ψ : RawGFormula) (hψ : ψ.varBound ≤ 1),
      IsGLB (Set.range fun u : GroundTerm ↦
        mk ⟨substVar0 u.1 ψ, by have := varBound_substVar0 u.2 ψ; omega⟩)
        (mk ⟨.all ψ, by simp; omega⟩))
    (hex : ∀ (ψ : RawGFormula) (hψ : ψ.varBound ≤ 1),
      IsLUB (Set.range fun u : GroundTerm ↦
        mk ⟨substVar0 u.1 ψ, by have := varBound_substVar0 u.2 ψ; omega⟩)
        (mk ⟨.ex ψ, by simp; omega⟩))
    {V : GoedelSet} (e : Q → ℝ)
    (he_bot : e ⊥ = 0) (he_top : e ⊤ = 1) (he_mono : StrictMono e) (he_mem : ∀ q, e q ∈ V)
    (he_glb : ∀ (S : Set Q) (a : Q), IsGLB S a → S.Nonempty → sInf (e '' S) = e a)
    (he_lub : ∀ (S : Set Q) (a : Q), IsLUB S a → S.Nonempty → sSup (e '' S) = e a) :
    ∃ I : GInterp stdLang V GroundTerm,
      ∀ {d : ℕ} (xs : Fin d → GroundTerm) (ψ : GFormula stdLang Empty d),
        I.eval Empty.elim xs ψ =
          e (mk ⟨instFormula (List.ofFn fun i ↦ (xs i).1) (ofGFormula ψ), by
            have h1 := varBound_instFormula (varBound_list_ofFn_ground xs) (ofGFormula ψ)
            have h2 := varBound_ofGFormula ψ
            simp only [List.length_ofFn] at h1; omega⟩) := by
  let I : GInterp stdLang V GroundTerm :=
    { funMap := fun {l} f ys ↦
        ⟨.func f (List.ofFn fun i ↦ (ys i).1), varBound_func_ofFn_ground f ys⟩
      relMap := fun {l} R ys ↦
        e (mk ⟨.rel R (List.ofFn fun i ↦ (ys i).1), varBound_rel_ofFn_ground R ys⟩)
      relMap_mem := fun _ _ ↦ he_mem _ }
  have hterm : ∀ {d : ℕ} (xs : Fin d → GroundTerm) (t : stdLang.Term (Empty ⊕ Fin d)),
      (I.realizeTerm (Sum.elim Empty.elim xs) t).1 =
        instTerm (List.ofFn fun i ↦ (xs i).1) (ofGTerm t) := by
    intro d xs t
    induction t with
    | var v =>
      cases v with
      | inl emp => exact Empty.elim emp
      | inr i =>
        simp [GInterp.realizeTerm_var, ofGTerm_var, instTerm_var, i.2]
    | @func k f ts ih =>
      simp only [GInterp.realizeTerm_func, I, ofGTerm_func, instTerm_func]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        simp only [List.getElem_ofFn, List.getElem_map]
        exact ih ⟨i, by simpa using hi₁⟩
  refine ⟨I, fun {d} xs ψ ↦ ?_⟩
  induction ψ with
  | bot =>
    simp only [GInterp.eval_bot, ofGFormula_bot, instFormula, hbot, he_bot]
  | @rel n k R ts =>
    simp only [GInterp.eval_rel, I, ofGFormula_rel, instFormula]
    congr 4
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp only [List.getElem_ofFn, List.getElem_map]
      exact hterm xs (ts ⟨i, by simpa using hi₁⟩)
  | @and n a b iha ihb =>
    simp only [GInterp.eval_and, iha, ihb, ofGFormula_and, instFormula]
    have ha0 : (instFormula (List.ofFn fun i ↦ (xs i).1) (ofGFormula a)).varBound = 0 := by
      have h1 := varBound_instFormula (varBound_list_ofFn_ground xs) (ofGFormula a)
      have h2 := varBound_ofGFormula a; simp only [List.length_ofFn] at h1; omega
    have hb0 : (instFormula (List.ofFn fun i ↦ (xs i).1) (ofGFormula b)).varBound = 0 := by
      have h1 := varBound_instFormula (varBound_list_ofFn_ground xs) (ofGFormula b)
      have h2 := varBound_ofGFormula b; simp only [List.length_ofFn] at h1; omega
    rw [hand ⟨_, ha0⟩ ⟨_, hb0⟩, he_mono.monotone.map_min]
  | @or n a b iha ihb =>
    simp only [GInterp.eval_or, iha, ihb, ofGFormula_or, instFormula]
    have ha0 : (instFormula (List.ofFn fun i ↦ (xs i).1) (ofGFormula a)).varBound = 0 := by
      have h1 := varBound_instFormula (varBound_list_ofFn_ground xs) (ofGFormula a)
      have h2 := varBound_ofGFormula a; simp only [List.length_ofFn] at h1; omega
    have hb0 : (instFormula (List.ofFn fun i ↦ (xs i).1) (ofGFormula b)).varBound = 0 := by
      have h1 := varBound_instFormula (varBound_list_ofFn_ground xs) (ofGFormula b)
      have h2 := varBound_ofGFormula b; simp only [List.length_ofFn] at h1; omega
    rw [hor ⟨_, ha0⟩ ⟨_, hb0⟩, he_mono.monotone.map_max]
  | @imp n a b iha ihb =>
    simp only [GInterp.eval_imp, iha, ihb, ofGFormula_imp, instFormula]
    have ha0 : (instFormula (List.ofFn fun i ↦ (xs i).1) (ofGFormula a)).varBound = 0 := by
      have h1 := varBound_instFormula (varBound_list_ofFn_ground xs) (ofGFormula a)
      have h2 := varBound_ofGFormula a; simp only [List.length_ofFn] at h1; omega
    have hb0 : (instFormula (List.ofFn fun i ↦ (xs i).1) (ofGFormula b)).varBound = 0 := by
      have h1 := varBound_instFormula (varBound_list_ofFn_ground xs) (ofGFormula b)
      have h2 := varBound_ofGFormula b; simp only [List.length_ofFn] at h1; omega
    rw [himp ⟨_, ha0⟩ ⟨_, hb0⟩]
    set qa := mk ⟨instFormula (List.ofFn fun i ↦ (xs i).1) (ofGFormula a), ha0⟩
    set qb := mk ⟨instFormula (List.ofFn fun i ↦ (xs i).1) (ofGFormula b), hb0⟩
    by_cases hle : qa ≤ qb
    · simp only [hle, ↓reduceIte, he_top, goedelImp_of_le (he_mono.monotone hle)]
    · simp only [hle, ↓reduceIte, goedelImp_of_gt (he_mono (not_le.mp hle))]
  | @all n a ih =>
    simp only [GInterp.eval_all, ih, ofGFormula_all, instFormula]
    set ψ := instFormula (List.ofFn fun i ↦ (xs i).1) (ofGFormula a)
    have hψ1 : ψ.varBound ≤ 1 := by
      have h1 := varBound_instFormula (varBound_list_ofFn_ground xs) (ofGFormula a)
      have h2 := varBound_ofGFormula a
      simp only [List.length_ofFn] at h1
      change ψ.varBound ≤ _ at h1; omega
    let S : Set Q := Set.range fun u : GroundTerm ↦
      mk ⟨substVar0 u.1 ψ, by have := varBound_substVar0 u.2 ψ; omega⟩
    have hrange : (Set.range fun u : GroundTerm ↦
        e (mk ⟨instFormula
          (List.ofFn fun i : Fin (n + 1) ↦ (Fin.snoc (α := fun _ ↦ GroundTerm) xs u i).1)
          (ofGFormula a), by
            have h1 := varBound_instFormula
              (varBound_list_ofFn_ground (Fin.snoc (α := fun _ ↦ GroundTerm) xs u)) (ofGFormula a)
            have h2 := varBound_ofGFormula a; simp only [List.length_ofFn] at h1; omega⟩)) =
        e '' S := by
      ext y; simp only [Set.mem_range, Set.mem_image, S]
      constructor
      · rintro ⟨u, rfl⟩
        refine ⟨mk ⟨substVar0 u.1 ψ, _⟩, ⟨u, rfl⟩, ?_⟩
        congr 2; refine Subtype.ext ?_; dsimp only
        rw [list_ofFn_snoc_val xs u,
          substVar0_instFormula (varBound_list_ofFn_ground xs) u.1 (ofGFormula a)]
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
        refine ⟨u, ?_⟩
        congr 2; refine Subtype.ext ?_; dsimp only
        rw [list_ofFn_snoc_val xs u,
          substVar0_instFormula (varBound_list_ofFn_ground xs) u.1 (ofGFormula a)]
    rw [hrange]
    exact he_glb S _ (hall ψ hψ1) (Set.range_nonempty _)
  | @ex n a ih =>
    simp only [GInterp.eval_ex, ih, ofGFormula_ex, instFormula]
    set ψ := instFormula (List.ofFn fun i ↦ (xs i).1) (ofGFormula a)
    have hψ1 : ψ.varBound ≤ 1 := by
      have h1 := varBound_instFormula (varBound_list_ofFn_ground xs) (ofGFormula a)
      have h2 := varBound_ofGFormula a
      simp only [List.length_ofFn] at h1
      change ψ.varBound ≤ _ at h1; omega
    let S : Set Q := Set.range fun u : GroundTerm ↦
      mk ⟨substVar0 u.1 ψ, by have := varBound_substVar0 u.2 ψ; omega⟩
    have hrange : (Set.range fun u : GroundTerm ↦
        e (mk ⟨instFormula
          (List.ofFn fun i : Fin (n + 1) ↦ (Fin.snoc (α := fun _ ↦ GroundTerm) xs u i).1)
          (ofGFormula a), by
            have h1 := varBound_instFormula
              (varBound_list_ofFn_ground (Fin.snoc (α := fun _ ↦ GroundTerm) xs u)) (ofGFormula a)
            have h2 := varBound_ofGFormula a; simp only [List.length_ofFn] at h1; omega⟩)) =
        e '' S := by
      ext y; simp only [Set.mem_range, Set.mem_image, S]
      constructor
      · rintro ⟨u, rfl⟩
        refine ⟨mk ⟨substVar0 u.1 ψ, _⟩, ⟨u, rfl⟩, ?_⟩
        congr 2; refine Subtype.ext ?_; dsimp only
        rw [list_ofFn_snoc_val xs u,
          substVar0_instFormula (varBound_list_ofFn_ground xs) u.1 (ofGFormula a)]
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
        refine ⟨u, ?_⟩
        congr 2; refine Subtype.ext ?_; dsimp only
        rw [list_ofFn_snoc_val xs u,
          substVar0_instFormula (varBound_list_ofFn_ground xs) u.1 (ofGFormula a)]
    rw [hrange]
    exact he_lub S _ (hex ψ hψ1) (Set.range_nonempty _)

private theorem exists_termModel_with_eval_lt_one {V : GoedelSet} {Q : Type} [LinearOrder Q]
    [OrderBot Q] [OrderTop Q] (mk : RawSent → Q)
    (hbot : mk ⟨.bot, RawGFormula.varBound_bot⟩ = ⊥)
    (hand : ∀ a b : RawSent, mk ⟨.and a.1 b.1, by simp [a.2, b.2]⟩ = min (mk a) (mk b))
    (hor : ∀ a b : RawSent, mk ⟨.or a.1 b.1, by simp [a.2, b.2]⟩ = max (mk a) (mk b))
    (himp : ∀ a b : RawSent,
      mk ⟨.imp a.1 b.1, by simp [a.2, b.2]⟩ = if mk a ≤ mk b then ⊤ else mk b)
    (hall : ∀ (ψ : RawGFormula) (hψ : ψ.varBound ≤ 1),
      IsGLB (Set.range fun u : GroundTerm ↦
        mk ⟨substVar0 u.1 ψ, by have := varBound_substVar0 u.2 ψ; omega⟩)
        (mk ⟨.all ψ, by simp; omega⟩))
    (hex : ∀ (ψ : RawGFormula) (hψ : ψ.varBound ≤ 1),
      IsLUB (Set.range fun u : GroundTerm ↦
        mk ⟨substVar0 u.1 ψ, by have := varBound_substVar0 u.2 ψ; omega⟩)
        (mk ⟨.ex ψ, by simp; omega⟩))
    (e : Q → ℝ) (he_bot : e ⊥ = 0) (he_top : e ⊤ = 1) (he_mono : StrictMono e)
    (he_mem : ∀ q : Q, e q ∈ V)
    (he_glb : ∀ (S : Set Q) (a : Q), IsGLB S a → S.Nonempty → sInf (e '' S) = e a)
    (he_lub : ∀ (S : Set Q) (a : Q), IsLUB S a → S.Nonempty → sSup (e '' S) = e a)
    (φ : GSentence stdLang) (hφ₀ : (ofGFormula φ).varBound = 0)
    (hφlt : mk ⟨ofGFormula φ, hφ₀⟩ < ⊤) :
    ∃ I : GInterp stdLang V GroundTerm,
      (∀ {n : ℕ} (xs : Fin n → GroundTerm) (ψ : GFormula stdLang Empty n),
        I.eval Empty.elim xs ψ =
          e (mk ⟨instFormula (List.ofFn fun i ↦ (xs i).1) (ofGFormula ψ),
            by have h1 := varBound_instFormula (varBound_list_ofFn_ground xs) (ofGFormula ψ)
               have h2 := varBound_ofGFormula ψ; simp only [List.length_ofFn] at h1; omega⟩)) ∧
      I.evalSentence φ < 1 := by
  obtain ⟨I, heval⟩ :=
    exists_termModel_of_embed mk hbot hand hor himp hall hex e
      he_bot he_top he_mono he_mem he_glb he_lub
  refine ⟨I, heval, ?_⟩
  rw [GInterp.evalSentence_eq, heval]
  have hnil : instFormula
      (List.ofFn fun i : Fin 0 ↦ (Fin.elim0 (α := GroundTerm) i).1) (ofGFormula φ) =
      ofGFormula φ := by simpa using instFormula_nil (ofGFormula φ)
  have hsub : (⟨instFormula
      (List.ofFn fun i : Fin 0 ↦ (Fin.elim0 (α := GroundTerm) i).1) (ofGFormula φ),
      by have h1 := varBound_instFormula (varBound_list_ofFn_ground Fin.elim0) (ofGFormula φ)
         have h2 := varBound_ofGFormula φ; simp only [List.length_ofFn] at h1; omega⟩ : RawSent) =
      ⟨ofGFormula φ, hφ₀⟩ := Subtype.ext hnil
  rw [hsub, ← he_top]
  exact he_mono hφlt

end TermModel

/-! ### Completeness and recursive enumerability for `G∞`, `G₀`, and finite `G_m` -/

section CompletenessAndRE

/-- Completeness of `G∞` for every Gödel set `V` containing a perfect subset `P` with `0 ∈ P`. -/
theorem gProv_std_complete_perfect_zero {V : GoedelSet} {P : Set ℝ}
    (hPV : P ⊆ V.carrier) (hP : Perfect P) (h0P : (0 : ℝ) ∈ P) (φ : GSentence stdLang) :
    Valid V φ ↔ GProv .std (ofGFormula φ) := by
  refine ⟨fun hval ↦ ?_, gProv_std_sound V⟩
  by_contra hunprov
  have hφ₀ : (ofGFormula φ).varBound = 0 := Nat.eq_zero_of_le_zero (varBound_ofGFormula φ)
  obtain ⟨Q, _, _, _, _, mk, _, _, hbot, _, _, hφlt, hbt, hand, hor, himp, hall, hex⟩ :=
    exists_lindenbaum_chain hφ₀ hunprov
  obtain ⟨e, he_bot, he_top, he_mono, he_mem, he_glb, he_lub⟩ :=
    exists_complete_embed_VStd (Q := Q) hbt
  obtain ⟨I, _, hI_lt⟩ := exists_termModel_with_eval_lt_one mk hbot hand hor himp hall hex e
    he_bot he_top he_mono he_mem he_glb he_lub φ hφ₀ hφlt
  obtain ⟨I', hI'_lt⟩ := exists_countermodel_perfect_zero hPV hP h0P I φ hI_lt
  have h1 := (valid_iff V φ).mp hval GroundTerm I'
  linarith

/-- If every neighborhood of `0` in `V` is uncountable, then `G_V = G_[0,1]`. -/
theorem goedelLogic_eq_VStd_of_uncountable_nhds_zero {V : GoedelSet}
    (h : ∀ U ∈ 𝓝 (0 : ℝ), ¬(U ∩ V.carrier).Countable) :
    GoedelLogic stdLang V = GoedelLogic stdLang VStd := by
  obtain ⟨P, hPV, hP, h0P⟩ := (uncountable_nhds_zero_iff_exists_perfect V).mp h
  have hVStd_perf : Perfect VStd.carrier := by
    refine ⟨VStd.isClosed, fun x hx ↦ ?_⟩
    have hx' : (0 : ℝ) ≤ x ∧ x ≤ 1 := mem_VStd_iff.mp hx
    rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    let y : ℝ := if x < 1 then min 1 (x + ε / 2) else max 0 (x - ε / 2)
    refine ⟨y, ⟨hball ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      dsimp only [y]
      split_ifs with hx1
      · rw [abs_of_nonneg (by simp only [sub_nonneg, le_min_iff]; constructor <;> linarith)]
        have : min 1 (x + ε / 2) ≤ x + ε / 2 := min_le_right _ _
        linarith
      · rw [abs_of_nonpos (by simp only [sub_nonpos, max_le_iff]; constructor <;> linarith)]
        have : x - ε / 2 ≤ max 0 (x - ε / 2) := le_max_right _ _
        linarith
    · refine mem_VStd_iff.mpr ?_
      dsimp only [y]
      split_ifs with hx1
      · exact ⟨by simp only [le_min_iff]; constructor <;> linarith, min_le_left _ _⟩
      · exact ⟨le_max_left _ _, by simp only [max_le_iff]; constructor <;> linarith⟩
    · dsimp only [y]
      split_ifs with hx1
      · intro heq
        have : x < min 1 (x + ε / 2) := lt_min hx1 (by linarith)
        linarith
      · intro heq
        have : max 0 (x - ε / 2) < x := max_lt (by linarith) (by linarith)
        linarith
  ext φ
  rw [mem_goedelLogic_iff, mem_goedelLogic_iff,
    gProv_std_complete_perfect_zero hPV hP h0P φ,
    gProv_std_complete_perfect_zero Set.Subset.rfl hVStd_perf VStd.zero_mem φ]

/-- Completeness of `G₀` for every uncountable Gödel set `V` in which `0` is isolated. -/
theorem gProv_iso0_complete {V : GoedelSet} (hunc : ¬V.carrier.Countable)
    (hiso : IsIsolatedIn V 0) (φ : GSentence stdLang) :
    Valid V φ ↔ GProv .iso0 (ofGFormula φ) := by
  refine ⟨fun hval ↦ ?_, gProv_iso0_sound hiso⟩
  by_contra hunprov
  have hφ₀ : (ofGFormula φ).varBound = 0 := Nat.eq_zero_of_le_zero (varBound_ofGFormula φ)
  obtain ⟨Q, _, _, _, _, mk, _, _, hbot, _, htop_iff, hφlt, hbt, hand, hor, himp, hall, hex⟩ :=
    exists_lindenbaum_chain hφ₀ hunprov
  obtain ⟨e, he_bot, he_top, he_mono, he_mem, he_glb, he_lub⟩ :=
    exists_complete_embed_VStd (Q := Q) hbt
  obtain ⟨I, heval, hI_lt⟩ := exists_termModel_with_eval_lt_one mk hbot hand hor himp hall hex e
    he_bot he_top he_mono he_mem he_glb he_lub φ hφ₀ hφlt
  have hiso0_I : ∀ {n : ℕ} (xs : Fin n → GroundTerm) (ψ : GFormula stdLang Empty (n + 1)),
      I.eval Empty.elim xs ψ.all = 0 →
      ∃ u : GroundTerm, I.eval Empty.elim (Fin.snoc xs u) ψ = 0 := by
    intro n xs ψ h0
    rw [heval] at h0
    set ψ' := instFormula (List.ofFn fun i ↦ (xs i).1) (ofGFormula ψ)
    have hψ'1 : ψ'.varBound ≤ 1 := by
      have h1 := varBound_instFormula (varBound_list_ofFn_ground xs) (ofGFormula ψ)
      have h2 := varBound_ofGFormula ψ
      simp only [List.length_ofFn] at h1
      change ψ'.varBound ≤ _ at h1; omega
    have hq_bot : mk ⟨.all ψ', by simp; omega⟩ = ⊥ :=
      he_mono.injective (by simpa [ofGFormula_all, instFormula, he_bot] using h0)
    have hnn_bot : mk ⟨.imp (.imp (.all ψ') .bot) .bot, by simp; omega⟩ = ⊥ := by
      have h1 : mk ⟨.imp (.all ψ') .bot, by simp; omega⟩ = ⊤ := by
        rw [himp ⟨.all ψ', by simp; omega⟩ ⟨.bot, RawGFormula.varBound_bot⟩, hq_bot, hbot]
        simp
      rw [himp ⟨.imp (.all ψ') .bot, by simp; omega⟩ ⟨.bot, RawGFormula.varBound_bot⟩, h1, hbot]
      simp [not_le.mpr hbt]
    have hax : henkinT .iso0 (ofGFormula φ)
        (.imp (.all (.imp (.imp ψ' .bot) .bot)) (.imp (.imp (.all ψ') .bot) .bot)) :=
      henkinT_of_gProv hφ₀ hunprov (.axIso0 rfl hψ'1)
    have hall_nn_ne_top : mk ⟨.all (.imp (.imp ψ' .bot) .bot), by simp; omega⟩ ≠ ⊤ := by
      intro htop
      have hT_all := (htop_iff ⟨.all (.imp (.imp ψ' .bot) .bot), by simp; omega⟩).mp htop
      have hT_nn := henkinT_mp hφ₀ hunprov (by simp; omega) (by simp; omega) hax hT_all
      have htop_nn := (htop_iff ⟨.imp (.imp (.all ψ') .bot) .bot, by simp; omega⟩).mpr hT_nn
      rw [hnn_bot] at htop_nn
      exact (ne_of_lt hbt) htop_nn
    have hex_u : ∃ u : GroundTerm,
        mk ⟨substVar0 u.1 (.imp (.imp ψ' .bot) .bot), by
          have := varBound_substVar0 u.2 (.imp (.imp ψ' .bot) .bot)
          simp only [RawGFormula.varBound_imp, RawGFormula.varBound_bot] at this; omega⟩ ≠ ⊤ := by
      by_contra hall_top
      push Not at hall_top
      have hglb := hall (.imp (.imp ψ' .bot) .bot) (by simp; omega)
      have hle_top : (⊤ : Q) ≤ mk ⟨.all (.imp (.imp ψ' .bot) .bot), by simp; omega⟩ :=
        hglb.2 (by rintro _ ⟨u, rfl⟩; dsimp only; rw [hall_top u])
      exact hall_nn_ne_top (le_antisymm le_top hle_top)
    obtain ⟨u, hu_ne⟩ := hex_u
    have hu_eq_bot : mk ⟨substVar0 u.1 ψ', by
        have := varBound_substVar0 u.2 ψ'; omega⟩ = ⊥ := by
      by_contra hne_bot
      have hgt : ⊥ < mk ⟨substVar0 u.1 ψ', by have := varBound_substVar0 u.2 ψ'; omega⟩ :=
        bot_lt_iff_ne_bot.mpr hne_bot
      have h1 : mk ⟨.imp (substVar0 u.1 ψ') .bot, by
          have := varBound_substVar0 u.2 ψ'; simp; omega⟩ = ⊥ := by
        rw [himp ⟨substVar0 u.1 ψ', by have := varBound_substVar0 u.2 ψ'; omega⟩
          ⟨.bot, RawGFormula.varBound_bot⟩, hbot]
        simp [not_le.mpr hgt]
      have h2 : mk ⟨.imp (.imp (substVar0 u.1 ψ') .bot) .bot, by
          have := varBound_substVar0 u.2 ψ'; simp; omega⟩ = ⊤ := by
        rw [himp ⟨.imp (substVar0 u.1 ψ') .bot, by
            have := varBound_substVar0 u.2 ψ'; simp; omega⟩
          ⟨.bot, RawGFormula.varBound_bot⟩, h1, hbot]
        simp
      exact hu_ne (by simpa [substVar0_imp, substVar0_bot] using h2)
    refine ⟨u, ?_⟩
    rw [heval]
    have hsub : (⟨instFormula
          (List.ofFn fun i : Fin (n + 1) ↦ (Fin.snoc (α := fun _ ↦ GroundTerm) xs u i).1)
          (ofGFormula ψ),
        by have h1 := varBound_instFormula
             (varBound_list_ofFn_ground (Fin.snoc (α := fun _ ↦ GroundTerm) xs u)) (ofGFormula ψ)
           have h2 := varBound_ofGFormula ψ; simp only [List.length_ofFn] at h1; omega⟩ : RawSent) =
        ⟨substVar0 u.1 ψ', by have := varBound_substVar0 u.2 ψ'; omega⟩ := by
      refine Subtype.ext ?_; dsimp only
      rw [list_ofFn_snoc_val xs u,
        substVar0_instFormula (varBound_list_ofFn_ground xs) u.1 (ofGFormula ψ)]
    rw [hsub, hu_eq_bot, he_bot]
  obtain ⟨I', hI'_lt⟩ := exists_countermodel_perfect_iso0 hunc hiso I hiso0_I φ hI_lt
  have h1 := (valid_iff V φ).mp hval GroundTerm I'
  linarith

private theorem mk_finAxAux_lt_top_of_chain
    {Q : Type} [LinearOrder Q] [OrderBot Q] [OrderTop Q]
    (mk : RawSent → Q)
    (hor : ∀ a b : RawSent, mk ⟨.or a.1 b.1, by simp [a.2, b.2]⟩ = max (mk a) (mk b))
    (himp : ∀ a b : RawSent, mk ⟨.imp a.1 b.1, by simp [a.2, b.2]⟩ =
      if mk a ≤ mk b then ⊤ else mk b) :
    ∀ (prev : RawSent) (as : List RawSent),
      (∀ i : Fin as.length,
        mk (if i.1 = 0 then prev else as[i.1 - 1]'(by omega)) < mk as[i.1]) →
      mk (as.getLastD prev) < ⊤ →
      mk ⟨finAxAux prev.1 (as.map Subtype.val),
        varBound_finAxAux prev.2 (fun _ hx ↦ by
          rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; exact a.2)⟩ < ⊤
  | prev, [], _, hlast => by simpa [finAxAux_nil] using hlast
  | prev, a :: rest, hsteps, hlast => by
    simp only [List.map_cons, finAxAux_cons]
    have h_or := hor ⟨.imp a.1 prev.1, by simp [a.2, prev.2]⟩
      ⟨finAxAux a.1 (rest.map Subtype.val),
        varBound_finAxAux a.2 (fun _ hx ↦ by
          rcases List.mem_map.mp hx with ⟨b, _, rfl⟩; exact b.2)⟩
    rw [h_or, max_lt_iff]
    constructor
    · have h0 : mk prev < mk a := by simpa using hsteps ⟨0, by simp⟩
      rw [himp a prev]
      simp only [not_le.mpr h0, ↓reduceIte]
      exact lt_of_lt_of_le h0 le_top
    · refine mk_finAxAux_lt_top_of_chain mk hor himp a rest ?_ ?_
      · intro j
        have hj := hsteps j.succ
        rcases j with ⟨idx, hidx⟩
        cases idx with
        | zero => simpa using hj
        | succ k => simpa using hj
      · cases rest with
        | nil => simpa using hlast
        | cons b bs =>
          simp only [List.getLastD_cons] at hlast ⊢
          exact hlast

/-- Completeness of `G_m` (`2 ≤ m`) for the `m`-valued Gödel set `VFin m hm`. -/
theorem gProv_fin_complete {m : ℕ} (hm : 2 ≤ m) (φ : GSentence stdLang) :
    Valid (VFin m hm) φ ↔ GProv (.fin m) (ofGFormula φ) := by
  refine ⟨fun hval ↦ ?_, gProv_fin_sound hm⟩
  by_contra hunprov
  have hφ₀ : (ofGFormula φ).varBound = 0 := Nat.eq_zero_of_le_zero (varBound_ofGFormula φ)
  obtain ⟨Q, _, _, _, _, mk, _, hsurj, hbot, _, htop_iff, hφlt, hbt, hand, hor, himp, hall, hex⟩ :=
    exists_lindenbaum_chain hφ₀ hunprov
  have hno_chain : ¬∃ f : Fin (m + 1) → Q, StrictMono f := by
    rintro ⟨f, hf⟩
    choose rep hrep using fun i : Fin (m - 1) ↦ hsurj (f ⟨i.1 + 1, by omega⟩)
    let as : List RawSent := List.ofFn rep
    have hlen : (as.map Subtype.val).length = m - 1 := by simp [as]
    have has0 : ∀ a ∈ as.map Subtype.val, a.varBound = 0 := fun _ hx ↦ by
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; exact a.2
    have hsteps : ∀ i : Fin as.length,
        mk (if i.1 = 0 then ⟨.bot, RawGFormula.varBound_bot⟩ else as[i.1 - 1]'(by omega)) <
          mk as[i.1] := by
      intro i
      have hi_lt : i.1 < m - 1 := by simpa [as] using i.2
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceIte, hbot]
        have hget : as[0]'(by simp [as]; omega) = rep ⟨0, by omega⟩ := by simp [as]
        rw [hget, hrep ⟨0, by omega⟩]
        exact lt_of_le_of_lt bot_le
          (hf (show (⟨0, by omega⟩ : Fin (m + 1)) < ⟨1, by omega⟩ by
            simp only [Fin.mk_lt_mk]; omega))
      · simp only [hi0, ↓reduceIte]
        have hget1 : as[i.1 - 1]'(by omega) = rep ⟨i.1 - 1, by omega⟩ := by simp [as]
        have hget2 : as[i.1] = rep ⟨i.1, hi_lt⟩ := by simp [as]
        rw [hget1, hget2, hrep, hrep]
        exact hf (show (⟨(i.1 - 1) + 1, by omega⟩ : Fin (m + 1)) < ⟨i.1 + 1, by omega⟩ by
          simp only [Fin.mk_lt_mk]; omega)
    have hlast : mk (as.getLastD ⟨.bot, RawGFormula.varBound_bot⟩) < ⊤ := by
      have hne : as ≠ [] := by intro h; have := congrArg List.length h; simp [as] at this; omega
      have hlen_as : as.length = m - 1 := by simp [as]
      have hget : as.getLastD ⟨.bot, RawGFormula.varBound_bot⟩ = rep ⟨m - 2, by omega⟩ := by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some,
          List.getLast_eq_getElem]
        simp only [as, hlen_as, List.getElem_ofFn]
        congr 1
      rw [hget, hrep]
      exact lt_of_lt_of_le
        (hf (show (⟨m - 2 + 1, by omega⟩ : Fin (m + 1)) < ⟨m, by omega⟩ by
          simp only [Fin.mk_lt_mk]; omega)) le_top
    have hlt := mk_finAxAux_lt_top_of_chain mk hor himp ⟨.bot, RawGFormula.varBound_bot⟩ as
      hsteps hlast
    have hT := henkinT_of_gProv hφ₀ hunprov (.axFin rfl hlen has0)
    have htop := (htop_iff ⟨finAxAux .bot (as.map Subtype.val),
      varBound_finAxAux RawGFormula.varBound_bot has0⟩).mpr hT
    exact (ne_of_lt hlt) htop
  have hfin_Q : (Set.univ : Set Q).Finite := by
    by_contra hinf
    obtain ⟨S, _, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf (m + 1)
    exact hno_chain ⟨S.orderEmbOfFin hScard, (S.orderEmbOfFin hScard).strictMono⟩
  have _ : Finite Q := Set.finite_univ_iff.mp hfin_Q
  let _ : Fintype Q := Fintype.ofFinite Q
  have hcard_le : Fintype.card Q ≤ m := by
    by_contra hgt
    have hle : m + 1 ≤ Fintype.card Q := by omega
    let iso : Fin (Fintype.card Q) ≃o Q := Fintype.orderIsoFinOfCardEq Q rfl
    exact hno_chain ⟨fun i ↦ iso ⟨i.1, by omega⟩,
      fun a b hab ↦ iso.strictMono (by exact Fin.mk_lt_mk.mpr hab)⟩
  have hcard_ge : 2 ≤ Fintype.card Q := by
    have hne : (⊥ : Q) ≠ ⊤ := ne_of_lt hbt
    have h2 : ({⊥, ⊤} : Finset Q).card ≤ Fintype.card Q := Finset.card_le_univ _
    rw [Finset.card_pair hne] at h2
    exact h2
  set k := Fintype.card Q
  let iso : Q ≃o Fin k := (Fintype.orderIsoFinOfCardEq Q rfl).symm
  let e : Q → ℝ := fun q ↦
    if (iso q).1 + 1 = k then 1 else 1 - 1 / (((iso q).1 : ℝ) + 1)
  have hiso_bot : (iso ⊥).1 = 0 := by
    have hle : iso ⊥ ≤ ⟨0, by omega⟩ := by
      have : (⊥ : Q) ≤ iso.symm ⟨0, by omega⟩ := bot_le
      simpa using iso.monotone this
    exact Nat.eq_zero_of_le_zero hle
  have hiso_top : (iso ⊤).1 = k - 1 := by
    have hge : ⟨k - 1, by omega⟩ ≤ iso ⊤ := by
      have h2 := iso.monotone (show iso.symm ⟨k - 1, by omega⟩ ≤ ⊤ from le_top)
      simpa only [OrderIso.apply_symm_apply] using h2
    have hlt := (iso ⊤).2
    change k - 1 ≤ (iso ⊤).1 at hge
    omega
  have he_bot : e ⊥ = 0 := by
    have hne : (0 : ℕ) + 1 ≠ k := by omega
    simp only [e, hiso_bot, hne, ↓reduceIte]
    norm_num
  have he_top : e ⊤ = 1 := by
    have heq : (iso ⊤).1 + 1 = k := by omega
    simp only [e, heq, ↓reduceIte]
  have he_mono : StrictMono e := by
    intro a b hab
    have hlt : (iso a).1 < (iso b).1 := iso.strictMono hab
    have ha_ne : (iso a).1 + 1 ≠ k := by have := (iso b).2; omega
    simp only [e, ha_ne, ↓reduceIte]
    by_cases hb_eq : (iso b).1 + 1 = k
    · simp only [hb_eq, ↓reduceIte]
      have hpos : (0 : ℝ) < 1 / (((iso a).1 : ℝ) + 1) := by positivity
      linarith
    · simp only [hb_eq, ↓reduceIte]
      have hltR : ((iso a).1 : ℝ) + 1 < ((iso b).1 : ℝ) + 1 := by
        exact_mod_cast Nat.add_lt_add_right hlt 1
      have hpos : (0 : ℝ) < ((iso a).1 : ℝ) + 1 := by positivity
      have hdiv : 1 / (((iso b).1 : ℝ) + 1) < 1 / (((iso a).1 : ℝ) + 1) :=
        one_div_lt_one_div_of_lt hpos hltR
      linarith
  have he_mem : ∀ q : Q, e q ∈ VFin m hm := by
    intro q
    simp only [e]
    split_ifs with hq
    · exact (VFin m hm).one_mem
    · rw [mem_VFin_iff]
      have hq_lt := (iso q).2
      exact Or.inr ⟨(iso q).1, by omega, rfl⟩
  have he_glb : ∀ (S : Set Q) (a : Q), IsGLB S a → S.Nonempty → sInf (e '' S) = e a := by
    intro S a hglb hne
    have hSfin : S.Finite := Set.toFinite S
    obtain ⟨s₀, hs₀, hmin⟩ := hSfin.exists_minimal hne
    have hmin_le : ∀ s ∈ S, s₀ ≤ s := fun s hs ↦ by
      by_contra hlt
      exact hlt (hmin hs (le_of_lt (not_le.mp hlt)))
    have ha_eq : a = s₀ := le_antisymm (hglb.1 hs₀) (hglb.2 hmin_le)
    subst ha_eq
    apply le_antisymm
    · exact csInf_le ⟨0, by rintro _ ⟨s, _, rfl⟩; exact (VFin m hm).nonneg (he_mem s)⟩
        ⟨a, hs₀, rfl⟩
    · refine le_csInf (hne.image e) ?_
      rintro _ ⟨s, hs, rfl⟩
      exact he_mono.monotone (hmin_le s hs)
  have he_lub : ∀ (S : Set Q) (a : Q), IsLUB S a → S.Nonempty → sSup (e '' S) = e a := by
    intro S a hlub hne
    have hSfin : S.Finite := Set.toFinite S
    obtain ⟨s₀, hs₀, hmax⟩ := hSfin.exists_maximal hne
    have hmax_ge : ∀ s ∈ S, s ≤ s₀ := fun s hs ↦ by
      by_contra hlt
      exact hlt (hmax hs (le_of_lt (not_le.mp hlt)))
    have ha_eq : a = s₀ := le_antisymm (hlub.2 hmax_ge) (hlub.1 hs₀)
    subst ha_eq
    apply le_antisymm
    · refine csSup_le (hne.image e) ?_
      rintro _ ⟨s, hs, rfl⟩
      exact he_mono.monotone (hmax_ge s hs)
    · exact le_csSup ⟨1, by rintro _ ⟨s, _, rfl⟩; exact (VFin m hm).le_one (he_mem s)⟩
        ⟨a, hs₀, rfl⟩
  obtain ⟨I, _, hI_lt⟩ := exists_termModel_with_eval_lt_one mk hbot hand hor himp hall hex e
    he_bot he_top he_mono he_mem he_glb he_lub φ hφ₀ hφlt
  have h1 := (valid_iff (VFin m hm) φ).mp hval GroundTerm I
  linarith

/-- Validity in `G_V` is recursively enumerable for every finite Gödel set `V`. -/
theorem rePred_valid_of_finite {V : GoedelSet} (hfin : V.carrier.Finite) :
    REPred (Valid (L := stdLang) V) := by
  set m := V.carrier.ncard
  have hm : 2 ≤ m := by
    have hsub : ({(0 : ℝ), 1} : Set ℝ) ⊆ V.carrier := by
      rintro x (rfl | rfl)
      · exact V.zero_mem
      · exact V.one_mem
    have h2 : ({(0 : ℝ), 1} : Set ℝ).ncard ≤ V.carrier.ncard := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_pair (by norm_num : (0 : ℝ) ≠ 1)] at h2
    exact h2
  obtain ⟨iso⟩ := exists_orderIso_VFin hm hfin rfl
  have heq : Valid (L := stdLang) V = fun φ ↦ GProv (.fin m) (ofGFormula φ) := by
    funext φ
    have hlog := goedelLogic_eq_of_orderIso (L := stdLang) iso
    have hiff : Valid V φ ↔ Valid (VFin m hm) φ := by
      simpa [mem_goedelLogic_iff] using Set.ext_iff.mp hlog φ
    exact propext (hiff.trans (gProv_fin_complete hm φ))
  rw [heq]
  exact rePred_gProv (.fin m)

/-- Validity in `G_V` is recursively enumerable whenever `V` is uncountable and `0` is isolated
in `V`. -/
theorem rePred_valid_of_uncountable_zero_isolated {V : GoedelSet}
    (hunc : ¬V.carrier.Countable) (hiso : IsIsolatedIn V 0) :
    REPred (Valid (L := stdLang) V) := by
  have heq : Valid (L := stdLang) V = fun φ ↦ GProv .iso0 (ofGFormula φ) := by
    funext φ
    exact propext (gProv_iso0_complete hunc hiso φ)
  rw [heq]
  exact rePred_gProv .iso0

/-- Validity in `G_V` is recursively enumerable whenever every neighborhood of `0` in `V` is
uncountable (equivalently `0` belongs to a perfect subset of `V`). -/
theorem rePred_valid_of_uncountable_nhds_zero {V : GoedelSet}
    (h : ∀ U ∈ 𝓝 (0 : ℝ), ¬(U ∩ V.carrier).Countable) :
    REPred (Valid (L := stdLang) V) := by
  obtain ⟨P, hPV, hP, h0P⟩ := (uncountable_nhds_zero_iff_exists_perfect V).mp h
  have heq : Valid (L := stdLang) V = fun φ ↦ GProv .std (ofGFormula φ) := by
    funext φ
    exact propext (gProv_std_complete_perfect_zero hPV hP h0P φ)
  rw [heq]
  exact rePred_gProv .std

end CompletenessAndRE

end Papers.arxiv_2512_05772

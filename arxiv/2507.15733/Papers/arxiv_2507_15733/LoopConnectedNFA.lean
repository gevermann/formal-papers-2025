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

public import Papers.arxiv_2507_15733.Ochmanski
import Mathlib.Tactic.Linarith

/-!
# Loop-Connected NFAs and `ε`-NFAs (`[Kus07, Lemma 2.1]`, `[MusP99, Prop. 5]`)

This module implements Kleene state elimination over recognizable trace languages using
`FinNFA.traceConcatNFA` and `FinNFA.connectedStarNFA`, proving that every loop-connected `FinNFA`
or `ε`-NFA induces an effectively recognizable trace language. Used in Section 4 (`lem:write1`,
`main.tex` lines 1347–1434) of Dietrich Kuske,
*The theory of reachability in trace-pushdown systems* (`arXiv:2507.15733`).
-/

public section

namespace Papers.arxiv_2507_15733

universe u

namespace FinNFA

/-! ### Kleene State Elimination for Loop-Connected `FinNFA`s and `ε`-NFAs -/

/-- Base Kleene entry `M₀[p][q]` accepting `{[] | p = q} ∪ {[a] | a < S ∧ A.Step p a q}`. -/
def kleeneBaseEntry (S : ℕ) (A : FinNFA) (p q : ℕ) : FinNFA :=
  let edges :=
    A.validTrans.filterMap fun t =>
      if t.1 == p && t.2.2 == q && t.2.1 < S then some (FinNFA.singleton t.2.1) else none
  let base := FinNFA.bigUnion edges
  if p == q then FinNFA.nil.union base else base

/-- Lookup `(p, q)` in a `List (List FinNFA)` matrix, defaulting to `FinNFA.empty`. -/
def getNFAMat (mat : List (List FinNFA)) (p q : ℕ) : FinNFA :=
  (mat.getD p []).getD q FinNFA.empty

/-- Unfolding lemma for `FinNFA.getNFAMat`. -/
theorem getNFAMat_apply (mat : List (List FinNFA)) (p q : ℕ) :
    getNFAMat mat p q = (mat.getD p []).getD q FinNFA.empty := by rfl

/-- Initial `N × N` matrix for Kleene state elimination. -/
def kleeneInitMat (S : ℕ) (A : FinNFA) : List (List FinNFA) :=
  (List.range A.numStates).map fun p =>
    (List.range A.numStates).map fun q => kleeneBaseEntry S A p q

/-- One Kleene elimination step through pivot state `k`. -/
def kleeneStepMat (S : ℕ) (dep : ℕ → ℕ → Bool) (N k : ℕ)
    (mat : List (List FinNFA)) : List (List FinNFA) :=
  let star := connectedStarNFA S dep (getNFAMat mat k k)
  (List.range N).map fun p =>
    (List.range N).map fun q =>
      (getNFAMat mat p q).union
        (traceConcatNFA S dep (getNFAMat mat p k)
          (traceConcatNFA S dep star (getNFAMat mat k q)))

/-- Run `k` steps of Kleene elimination on `A`. -/
def kleeneMat (S : ℕ) (dep : ℕ → ℕ → Bool) (A : FinNFA) : ℕ → List (List FinNFA)
  | 0 => kleeneInitMat S A
  | k + 1 => kleeneStepMat S dep A.numStates k (kleeneMat S dep A k)

/-- Effective `FinNFA` accepting the trace closure `{w | ∃ u ∈ L(A), [w] = [u]}` of a
loop-connected `FinNFA` `A` (`[Kus07, Lemma 2.1]`, `[MusP99, Prop. 5]`). -/
def loopConnectedRecNFA (S : ℕ) (dep : ℕ → ℕ → Bool) (A : FinNFA) : FinNFA :=
  let mat := kleeneMat S dep A A.numStates
  FinNFA.bigUnion <|
    A.validInit.flatMap fun p =>
      A.validAccept.map fun q => getNFAMat mat p q

/-- Effective `FinNFA` accepting the trace closure of a loop-connected `ε`-NFA. -/
def loopConnectedEpsRecNFA (S : ℕ) (dep : ℕ → ℕ → Bool)
    (numStates : ℕ) (init : List ℕ)
    (symTrans : List (ℕ × ℕ × ℕ)) (epsTrans : List (ℕ × ℕ)) (accept : List ℕ) : FinNFA :=
  loopConnectedRecNFA S dep (FinNFA.ofEpsNFA numStates init symTrans epsTrans accept)

/-! ### Primitive Recursiveness of Kleene State Elimination -/

theorem primrec_kleeneBaseEntry {α : Type*} [Primcodable α]
    {S : α → ℕ} {A : α → FinNFA} {p q : α → ℕ}
    (hS : Primrec S) (hA : Primrec A) (hp : Primrec p) (hq : Primrec q) :
    Primrec fun a => kleeneBaseEntry (S a) (A a) (p a) (q a) := by
  have hedges : Primrec fun a =>
      (A a).validTrans.filterMap fun t =>
        if (t.1 == p a && t.2.2 == q a && decide (t.2.1 < S a)) = true then
          some (FinNFA.singleton t.2.1)
        else none :=
    Primrec.listFilterMap (primrec_validTrans.comp hA)
      (primrec_ite_bool
        (Primrec.and.comp
          (Primrec.and.comp
            (Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (hp.comp Primrec.fst))
            (Primrec.beq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
              (hq.comp Primrec.fst)))
          (Primrec.nat_lt.decide.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
            (hS.comp Primrec.fst)))
        (Primrec.option_some.comp
          (primrec_singleton.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
        (Primrec.const none)).to₂
  have hbase := primrec_bigUnion.comp hedges
  exact primrec_ite_bool (Primrec.beq.comp hp hq)
    (primrec₂_union.comp (Primrec.const FinNFA.nil) hbase) hbase

theorem primrec_getNFAMat {α : Type*} [Primcodable α]
    {mat : α → List (List FinNFA)} {p q : α → ℕ}
    (hmat : Primrec mat) (hp : Primrec p) (hq : Primrec q) :
    Primrec fun a => getNFAMat (mat a) (p a) (q a) :=
  primrec_list_getD (primrec_list_getD hmat hp (Primrec.const [])) hq (Primrec.const FinNFA.empty)

theorem primrec_kleeneInitMat {α : Type*} [Primcodable α] {S : α → ℕ} {A : α → FinNFA}
    (hS : Primrec S) (hA : Primrec A) :
    Primrec fun a => kleeneInitMat (S a) (A a) := by
  have hN := primrec_numStates.comp hA
  refine Primrec.list_map (Primrec.list_range.comp hN) ?_
  unfold Primrec₂
  exact Primrec.list_map (Primrec.list_range.comp (hN.comp Primrec.fst))
    (primrec_kleeneBaseEntry (hS.comp (Primrec.fst.comp Primrec.fst))
      (hA.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂

theorem primrec_kleeneStepMat {α : Type*} [Primcodable α]
    {S : α → ℕ} {dep : α → ℕ → ℕ → Bool} {N k : α → ℕ} {mat : α → List (List FinNFA)}
    (hS : Primrec S) (hdep : Primrec fun p : α × ℕ × ℕ => dep p.1 p.2.1 p.2.2)
    (hN : Primrec N) (hk : Primrec k) (hmat : Primrec mat) :
    Primrec fun a => kleeneStepMat (S a) (dep a) (N a) (k a) (mat a) := by
  have hstar : Primrec fun a => connectedStarNFA (S a) (dep a) (getNFAMat (mat a) (k a) (k a)) :=
    primrec_connectedStarNFA hS hdep (primrec_getNFAMat hmat hk hk)
  refine Primrec.list_map (Primrec.list_range.comp hN) ?_
  unfold Primrec₂
  refine Primrec.list_map (Primrec.list_range.comp (hN.comp Primrec.fst)) ?_
  unfold Primrec₂
  have ha : Primrec fun z : (α × ℕ) × ℕ => z.1.1 := Primrec.fst.comp Primrec.fst
  have hp : Primrec fun z : (α × ℕ) × ℕ => z.1.2 := Primrec.snd.comp Primrec.fst
  have hq : Primrec fun z : (α × ℕ) × ℕ => z.2 := Primrec.snd
  have hdepZ : Primrec fun p : ((α × ℕ) × ℕ) × ℕ × ℕ => dep p.1.1.1 p.2.1 p.2.2 :=
    hdep.comp ((ha.comp Primrec.fst).pair Primrec.snd)
  exact primrec₂_union.comp
    (primrec_getNFAMat (hmat.comp ha) hp hq)
    (primrec_traceConcatNFA (dep := fun z : (α × ℕ) × ℕ => dep z.1.1)
      (hS.comp ha) hdepZ (primrec_getNFAMat (hmat.comp ha) hp (hk.comp ha))
      (primrec_traceConcatNFA (dep := fun z : (α × ℕ) × ℕ => dep z.1.1)
        (hS.comp ha) hdepZ (hstar.comp ha)
        (primrec_getNFAMat (hmat.comp ha) (hk.comp ha) hq)))

theorem primrec_kleeneMat {α : Type*} [Primcodable α]
    {S : α → ℕ} {dep : α → ℕ → ℕ → Bool} {A : α → FinNFA} {k : α → ℕ}
    (hS : Primrec S) (hdep : Primrec fun p : α × ℕ × ℕ => dep p.1 p.2.1 p.2.2)
    (hA : Primrec A) (hk : Primrec k) :
    Primrec fun a => kleeneMat (S a) (dep a) (A a) (k a) := by
  have hdep' : Primrec fun p : (α × ℕ × List (List FinNFA)) × ℕ × ℕ => dep p.1.1 p.2.1 p.2.2 :=
    hdep.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  have hstep : Primrec fun p : α × ℕ × List (List FinNFA) =>
      kleeneStepMat (S p.1) (dep p.1) (A p.1).numStates p.2.1 p.2.2 :=
    primrec_kleeneStepMat (dep := fun p : α × ℕ × List (List FinNFA) => dep p.1)
      (hS.comp Primrec.fst) hdep' (primrec_numStates.comp (hA.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  refine (Primrec.nat_rec' hk (primrec_kleeneInitMat hS hA) hstep.to₂).of_eq fun a => ?_
  induction k a with
  | zero => rfl
  | succ n ih => dsimp only; rw [ih]; rfl

theorem primrec_loopConnectedRecNFA {α : Type*} [Primcodable α]
    {S : α → ℕ} {dep : α → ℕ → ℕ → Bool} {A : α → FinNFA}
    (hS : Primrec S) (hdep : Primrec fun p : α × ℕ × ℕ => dep p.1 p.2.1 p.2.2)
    (hA : Primrec A) :
    Primrec fun a => loopConnectedRecNFA (S a) (dep a) (A a) := by
  have hmat := primrec_kleeneMat hS hdep hA (primrec_numStates.comp hA)
  refine primrec_bigUnion.comp (Primrec.list_flatMap (primrec_validInit.comp hA) ?_)
  unfold Primrec₂
  exact Primrec.list_map (primrec_validAccept.comp (hA.comp Primrec.fst))
    (primrec_getNFAMat (hmat.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂

theorem primrec_loopConnectedEpsRecNFA {α : Type*} [Primcodable α]
    {S : α → ℕ} {dep : α → ℕ → ℕ → Bool}
    {numStates : α → ℕ} {init : α → List ℕ}
    {symTrans : α → List (ℕ × ℕ × ℕ)} {epsTrans : α → List (ℕ × ℕ)} {accept : α → List ℕ}
    (hS : Primrec S) (hdep : Primrec fun p : α × ℕ × ℕ => dep p.1 p.2.1 p.2.2)
    (hn : Primrec numStates) (hi : Primrec init) (hs : Primrec symTrans)
    (he : Primrec epsTrans) (ha : Primrec accept) :
    Primrec fun a => loopConnectedEpsRecNFA (S a) (dep a) (numStates a) (init a)
      (symTrans a) (epsTrans a) (accept a) :=
  primrec_loopConnectedRecNFA hS hdep (primrec_ofEpsNFA hn hi hs he ha)

end FinNFA

namespace DependenceAlphabet

variable {α : Type u} (D : DependenceAlphabet α)

/-! ### Kleene State Elimination Correctness for Loop-Connected NFAs -/

/-- A run from `p` to `q` in `A` whose strictly intermediate states are all `< k`. -/
private inductive ReachVia (A : FinNFA) (k : ℕ) : ℕ → List ℕ → ℕ → Prop where
  | nil {p : ℕ} (hp : p < A.numStates) : ReachVia A k p [] p
  | single {p a q : ℕ} (h : A.Step p a q) : ReachVia A k p [a] q
  | trans {p m q : ℕ} {u v : List ℕ} (hm : m < k)
      (hu : ReachVia A k p u m) (hv : ReachVia A k m v q) :
      ReachVia A k p (u ++ v) q

private theorem reachVia_mono {A : FinNFA} {k k' p q : ℕ} {w : List ℕ} (hle : k ≤ k')
    (h : ReachVia A k p w q) : ReachVia A k' p w q := by
  induction h with
  | nil hp => exact ReachVia.nil hp
  | single hs => exact ReachVia.single hs
  | trans hm _ _ ih1 ih2 => exact ReachVia.trans (lt_of_lt_of_le hm hle) ih1 ih2

private theorem reachVia_imp_reach {A : FinNFA} {k p q : ℕ} {w : List ℕ}
    (h : ReachVia A k p w q) : A.Reach p w q := by
  induction h with
  | nil hp => exact FinNFA.reach_nil.mpr ⟨hp, rfl⟩
  | single hs =>
    exact FinNFA.reach_cons.mpr ⟨_, hs, FinNFA.reach_nil.mpr ⟨(FinNFA.step_iff.mp hs).2.1, rfl⟩⟩
  | trans _ _ _ ih1 ih2 => exact FinNFA.reach_append.mpr ⟨_, ih1, ih2⟩

private theorem reach_imp_reachVia {A : FinNFA} {p q : ℕ} {w : List ℕ}
    (h : A.Reach p w q) : ReachVia A A.numStates p w q := by
  induction w generalizing p with
  | nil =>
    obtain ⟨hp, rfl⟩ := FinNFA.reach_nil.mp h
    exact ReachVia.nil hp
  | cons a ws ih =>
    obtain ⟨r, hst, hr⟩ := FinNFA.reach_cons.mp h
    simpa using ReachVia.trans (FinNFA.step_iff.mp hst).2.1 (ReachVia.single hst) (ih hr)

private theorem reachVia_succ_decomp {A : FinNFA} {k p q : ℕ} {w : List ℕ}
    (h : ReachVia A (k + 1) p w q) :
    ReachVia A k p w q ∨
      ∃ (u : List ℕ) (ms : List (List ℕ)) (v : List ℕ), w = u ++ ms.flatten ++ v ∧
        ReachVia A k p u k ∧ (∀ m ∈ ms, ReachVia A k k m k) ∧ ReachVia A k k v q := by
  induction h with
  | nil hp => exact Or.inl (ReachVia.nil hp)
  | single hs => exact Or.inl (ReachVia.single hs)
  | @trans p m q u v hm hu hv ihu ihv =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
    · rcases ihu with hu' | ⟨u₁, ms₁, v₁, rfl, hu₁, hms₁, hv₁⟩
      · rcases ihv with hv' | ⟨u₂, ms₂, v₂, rfl, hu₂, hms₂, hv₂⟩
        · exact Or.inl (ReachVia.trans hlt hu' hv')
        · exact Or.inr ⟨u ++ u₂, ms₂, v₂, by simp [List.append_assoc],
            ReachVia.trans hlt hu' hu₂, hms₂, hv₂⟩
      · rcases ihv with hv' | ⟨u₂, ms₂, v₂, rfl, hu₂, hms₂, hv₂⟩
        · exact Or.inr ⟨u₁, ms₁, v₁ ++ v, by simp [List.append_assoc],
            hu₁, hms₁, ReachVia.trans hlt hv₁ hv'⟩
        · refine Or.inr ⟨u₁, ms₁ ++ [v₁ ++ u₂] ++ ms₂, v₂,
            by simp [List.append_assoc], hu₁, fun x hx => ?_, hv₂⟩
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with (h1 | rfl) | h2
          · exact hms₁ x h1
          · exact ReachVia.trans hlt hv₁ hu₂
          · exact hms₂ x h2
    · rcases ihu with hu' | ⟨u₁, ms₁, v₁, rfl, hu₁, hms₁, hv₁⟩
      · rcases ihv with hv' | ⟨u₂, ms₂, v₂, rfl, hu₂, hms₂, hv₂⟩
        · exact Or.inr ⟨u, [], v, by simp, hu', by simp, hv'⟩
        · refine Or.inr ⟨u, u₂ :: ms₂, v₂, by simp [List.append_assoc], hu', fun x hx => ?_, hv₂⟩
          rcases List.mem_cons.mp hx with rfl | h2
          · exact hu₂
          · exact hms₂ x h2
      · rcases ihv with hv' | ⟨u₂, ms₂, v₂, rfl, hu₂, hms₂, hv₂⟩
        · refine Or.inr ⟨u₁, ms₁ ++ [v₁], v, by simp [List.append_assoc], hu₁, fun x hx => ?_, hv'⟩
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with h1 | rfl
          · exact hms₁ x h1
          · exact hv₁
        · refine Or.inr ⟨u₁, ms₁ ++ [v₁, u₂] ++ ms₂, v₂,
            by simp [List.append_assoc], hu₁, fun x hx => ?_, hv₂⟩
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with (h1 | rfl | rfl) | h2
          · exact hms₁ x h1
          · exact hv₁
          · exact hu₂
          · exact hms₂ x h2

private theorem getNFAMat_kleeneInit {S : ℕ} {A : FinNFA} {p q : ℕ}
    (hp : p < A.numStates) (hq : q < A.numStates) :
    FinNFA.getNFAMat (FinNFA.kleeneInitMat S A) p q = FinNFA.kleeneBaseEntry S A p q := by
  simp only [FinNFA.getNFAMat, FinNFA.kleeneInitMat, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hp, List.getElem?_range hq, Option.map_some,
    Option.getD_some]

private theorem getNFAMat_kleeneStep {S : ℕ} {dep : ℕ → ℕ → Bool} {N k p q : ℕ}
    {mat : List (List FinNFA)} (hp : p < N) (hq : q < N) :
    FinNFA.getNFAMat (FinNFA.kleeneStepMat S dep N k mat) p q =
      (FinNFA.getNFAMat mat p q).union
        (FinNFA.traceConcatNFA S dep (FinNFA.getNFAMat mat p k)
          (FinNFA.traceConcatNFA S dep (FinNFA.connectedStarNFA S dep (FinNFA.getNFAMat mat k k))
            (FinNFA.getNFAMat mat k q))) := by
  simp only [FinNFA.getNFAMat, FinNFA.kleeneStepMat, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hp, List.getElem?_range hq, Option.map_some,
    Option.getD_some]

private theorem kleeneMat_acceptsTrace [DecidableRel D.rel]
    {S : ℕ} (eα : α ≃ Fin S) {A : FinNFA}
    (hloop : ∀ q (w : List α), A.Reach q (w.map fun a => (eα a).val) q →
      D.IsConnected (wordAlph w)) :
    ∀ k ≤ A.numStates, ∀ p < A.numStates, ∀ q < A.numStates,
      D.AcceptsTrace eα (FinNFA.getNFAMat (FinNFA.kleeneMat S (D.depFn eα) A k) p q)
        {t | ∃ w : List α, D.toTrace w = t ∧ ReachVia A k p (w.map fun a => (eα a).val) q} := by
  intro k
  induction k with
  | zero =>
    intro _ p hp q hq
    rw [D.acceptsTrace_iff]
    intro w
    rw [FinNFA.kleeneMat, getNFAMat_kleeneInit hp hq]
    have hbase_mem : ∀ u : List α,
        (u.map fun a => (eα a).val) ∈ (FinNFA.kleeneBaseEntry S A p q).accepts ↔
          (p = q ∧ u = []) ∨ (∃ a : α, u = [a] ∧ A.Step p (eα a).val q) := by
      intro u
      simp only [FinNFA.kleeneBaseEntry]
      have hbig : (u.map fun a => (eα a).val) ∈
          (FinNFA.bigUnion (A.validTrans.filterMap fun t =>
            if t.1 == p && t.2.2 == q && t.2.1 < S then
              some (FinNFA.singleton t.2.1)
            else none)).accepts ↔
          ∃ a : α, u = [a] ∧ A.Step p (eα a).val q := by
        rw [FinNFA.mem_accepts_bigUnion]
        constructor
        · rintro ⟨B, hB, huB⟩
          simp only [List.mem_filterMap] at hB
          obtain ⟨⟨t1, ta, t3⟩, htr, hcond⟩ := hB
          obtain ⟨htrA, ht1, ht3⟩ := FinNFA.mem_validTrans.mp htr
          by_cases hc : (t1 == p && t3 == q && decide (ta < S)) = true
          · simp only [hc, ↓reduceIte, Option.some.injEq] at hcond
            subst hcond
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            rcases hc with ⟨⟨rfl, rfl⟩, _⟩
            rw [FinNFA.accepts_singleton] at huB
            change u.map (fun a => (eα a).val) = [ta] at huB
            cases u with
            | nil => simp at huB
            | cons a u' =>
              cases u' with
              | nil =>
                simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at huB
                exact ⟨a, rfl, FinNFA.step_iff.mpr ⟨ht1, ht3, huB.symm ▸ htrA⟩⟩
              | cons _ _ => simp at huB
          · simp [hc] at hcond
        · rintro ⟨a, rfl, hst⟩
          obtain ⟨ht1, ht3, htrA⟩ := FinNFA.step_iff.mp hst
          refine ⟨FinNFA.singleton (eα a).val, ?_, ?_⟩
          · simp only [List.mem_filterMap]
            refine ⟨(p, (eα a).val, q), FinNFA.mem_validTrans.mpr ⟨htrA, ht1, ht3⟩, ?_⟩
            simp [(eα a).isLt]
          · rw [FinNFA.accepts_singleton]; rfl
      by_cases hpq : p = q
      · subst hpq
        simp only [beq_self_eq_true, ↓reduceIte, FinNFA.accepts_union, Language.mem_add,
          FinNFA.accepts_nil, Language.mem_one, List.map_eq_nil_iff, true_and, hbig]
      · have hbeq : (p == q) = false := beq_false_of_ne hpq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hbig, hpq, false_and, false_or]
    constructor
    · rintro ⟨u, htu, hrv⟩
      generalize hwu : (u.map fun a => (eα a).val) = w' at hrv
      cases hrv with
      | nil _ =>
        have hu_nil : u = [] := List.map_eq_nil_iff.mp hwu
        subst hu_nil
        have hnil : w = [] :=
          (D.eq_of_toTrace_eq_of_length_le_one (by simpa using htu) (by simp)).symm
        subst hnil
        exact (hbase_mem []).mpr (Or.inl ⟨rfl, rfl⟩)
      | @single _ _ _ hst =>
        cases u with
        | nil => simp at hwu
        | cons a u' =>
          cases u' with
          | nil =>
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hwu
            subst hwu
            have hwa : w = [a] := (D.eq_of_toTrace_eq_of_length_le_one htu (by simp)).symm
            subst hwa
            exact (hbase_mem [a]).mpr (Or.inr ⟨a, rfl, hst⟩)
          | cons _ _ => simp at hwu
      | trans hm _ _ => omega
    · intro hacc
      rcases (hbase_mem w).mp hacc with ⟨rfl, rfl⟩ | ⟨a, rfl, hst⟩
      · exact ⟨[], rfl, ReachVia.nil hp⟩
      · exact ⟨[a], rfl, ReachVia.single hst⟩
  | succ k ih =>
    intro hk p hp q hq
    have hklt : k < A.numStates := hk
    have ih' := ih (Nat.le_of_lt hk)
    rw [FinNFA.kleeneMat, getNFAMat_kleeneStep hp hq]
    have hconn_k : ∀ t ∈ {t | ∃ w : List α, D.toTrace w = t ∧
        ReachVia A k k (w.map fun a => (eα a).val) k}, D.IsConnected (D.traceAlph t) := by
      rintro t ⟨u, rfl, hrv⟩
      rw [D.traceAlph_toTrace]
      exact hloop k u (reachVia_imp_reach hrv)
    have hstar := D.acceptsTrace_connectedStarNFA eα (ih' k hklt k hklt) hconn_k
    have hright := D.acceptsTrace_traceConcatNFA eα hstar (ih' k hklt q hq)
    have hprod := D.acceptsTrace_traceConcatNFA eα (ih' p hp k hklt) hright
    rw [D.acceptsTrace_iff]
    intro w
    rw [FinNFA.accepts_union, Language.mem_add]
    have hdirect := D.acceptsTrace_iff.mp (ih' p hp q hq) w
    have hvia := D.acceptsTrace_iff.mp hprod w
    constructor
    · rintro ⟨u, htu, hrv⟩
      rcases reachVia_succ_decomp hrv with hrv0 | ⟨u₁, ms, v₁, hsplit, hu₁, hms, hv₁⟩
      · exact Or.inl (hdirect.mp ⟨u, htu, hrv0⟩)
      · right
        apply hvia.mp
        have hlift : ∀ l : List ℕ, (∀ x ∈ l, x < S) →
            ∃ l' : List α, l'.map (fun a => (eα a).val) = l := by
          intro l hl
          induction l with
          | nil => exact ⟨[], rfl⟩
          | cons x xs ihl =>
            obtain ⟨xs', hxs'⟩ := ihl (fun y hy => hl y (List.mem_cons_of_mem x hy))
            exact ⟨eα.symm ⟨x, hl x List.mem_cons_self⟩ :: xs', by simp [hxs']⟩
        have hall_lt : ∀ x ∈ u₁ ++ ms.flatten ++ v₁, x < S := by
          intro x hx
          rw [← hsplit, List.mem_map] at hx
          obtain ⟨a, _, rfl⟩ := hx
          exact (eα a).isLt
        obtain ⟨u₁', hu₁'⟩ := hlift u₁ (fun x hx => hall_lt x (by simp [hx]))
        obtain ⟨v₁', hv₁'⟩ := hlift v₁ (fun x hx => hall_lt x (by simp [hx]))
        have hms_lift : ∃ ms' : List (List α),
            ms'.map (fun m => m.map fun a => (eα a).val) = ms := by
          have hall_ms : ∀ m ∈ ms, ∀ x ∈ m, x < S := fun m hm x hx =>
            hall_lt x (by
              simp only [List.mem_append, List.mem_flatten]; left; right; exact ⟨m, hm, hx⟩)
          clear hsplit hall_lt hms
          induction ms with
          | nil => exact ⟨[], rfl⟩
          | cons m ms ihms =>
            obtain ⟨m', hm'⟩ := hlift m (hall_ms m List.mem_cons_self)
            obtain ⟨ms', hms'⟩ := ihms (fun n hn => hall_ms n (List.mem_cons_of_mem m hn))
            exact ⟨m' :: ms', by simp [hm', hms']⟩
        obtain ⟨ms', rfl⟩ := hms_lift
        have hu_eq : u = u₁' ++ ms'.flatten ++ v₁' := by
          apply List.map_injective_iff.mpr (fun x y (h : (eα x).val = (eα y).val) =>
            eα.injective (Fin.ext h))
          rw [hsplit, List.map_append, List.map_append, hu₁', hv₁', List.map_flatten]
        rw [hu_eq, D.toTrace_append, D.toTrace_append] at htu
        have hflat_prod : D.toTrace ms'.flatten = (ms'.map D.toTrace).prod := by
          clear htu hsplit hu_eq hms hall_lt
          induction ms' with
          | nil => simp
          | cons m ms ihms => simp [D.toTrace_append, ihms]
        rw [D.mem_traceConcat]
        refine ⟨D.toTrace u₁', ⟨u₁', rfl, hu₁' ▸ hu₁⟩,
          D.toTrace ms'.flatten * D.toTrace v₁', ?_, by rw [← htu, mul_assoc]⟩
        rw [D.mem_traceConcat]
        refine ⟨D.toTrace ms'.flatten, ?_,
          D.toTrace v₁', ⟨v₁', rfl, hv₁' ▸ hv₁⟩, rfl⟩
        rw [D.mem_traceStar]
        refine ⟨ms'.map D.toTrace, fun t ht => ?_, hflat_prod⟩
        obtain ⟨m', hm', rfl⟩ := List.mem_map.mp ht
        exact ⟨m', rfl, hms _ (List.mem_map.mpr ⟨m', hm', rfl⟩)⟩
    · rintro (h1 | h2)
      · obtain ⟨u, htu, hrv⟩ := hdirect.mpr h1
        exact ⟨u, htu, reachVia_mono (Nat.le_succ k) hrv⟩
      · have h2' := hvia.mpr h2
        rw [D.mem_traceConcat] at h2'
        obtain ⟨_, ⟨u₁, rfl, hu₁⟩, _, h2'', htr⟩ := h2'
        rw [D.mem_traceConcat] at h2''
        obtain ⟨_, hstar', _, ⟨v₁, rfl, hv₁⟩, rfl⟩ := h2''
        rw [D.mem_traceStar] at hstar'
        obtain ⟨tsl, htsl, rfl⟩ := hstar'
        have hex_list : ∃ ms : List (List α),
            (ms.map D.toTrace).prod = tsl.prod ∧
            ∀ m ∈ ms, ReachVia A k k (m.map fun a => (eα a).val) k := by
          clear htr
          induction tsl with
          | nil => exact ⟨[], rfl, by simp⟩
          | cons t rest ihr =>
            obtain ⟨m, rfl, hm⟩ := htsl t List.mem_cons_self
            obtain ⟨ms, hprod, hms⟩ := ihr (fun x hx => htsl x (List.mem_cons_of_mem _ hx))
            refine ⟨m :: ms, by simp [hprod], fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hm
            · exact hms x hx'
        obtain ⟨ms, hms_prod, hms_rv⟩ := hex_list
        have hrv_flat : ReachVia A (k + 1) k (ms.flatten.map fun a => (eα a).val) k := by
          clear hms_prod htr
          induction ms with
          | nil => exact ReachVia.nil hklt
          | cons m rest ihms =>
            rw [List.flatten_cons, List.map_append]
            exact ReachVia.trans (Nat.lt_succ_self k)
              (reachVia_mono (Nat.le_succ k) (hms_rv m List.mem_cons_self))
              (ihms fun x hx => hms_rv x (List.mem_cons_of_mem m hx))
        have hflat_prod : D.toTrace ms.flatten = (ms.map D.toTrace).prod := by
          clear hms_prod hms_rv hrv_flat htr
          induction ms with
          | nil => simp
          | cons m rest ihms => simp [D.toTrace_append, ihms]
        refine ⟨u₁ ++ ms.flatten ++ v₁, ?_, ?_⟩
        · rw [D.toTrace_append, D.toTrace_append, hflat_prod, hms_prod, mul_assoc, ← htr]
        · rw [List.map_append, List.map_append]
          exact ReachVia.trans (Nat.lt_succ_self k)
            (ReachVia.trans (Nat.lt_succ_self k)
              (reachVia_mono (Nat.le_succ k) hu₁) hrv_flat)
            (reachVia_mono (Nat.le_succ k) hv₁)

/-- Effective recognizability of loop-connected `FinNFA`s (`[Kus07, Lemma 2.1]`,
`[MusP99, Prop. 5]`): if every loop `q -w→ q` in `A` has connected alphabet, then
`FinNFA.loopConnectedRecNFA S (D.depFn eα) A` accepts `tracePreimage [L(A)]`. -/
theorem acceptsTrace_loopConnectedRecNFA [DecidableRel D.rel]
    {S : ℕ} (eα : α ≃ Fin S) {A : FinNFA}
    (hloop : ∀ q (w : List α), A.Reach q (w.map fun a => (eα a).val) q →
      D.IsConnected (wordAlph w)) :
    D.AcceptsTrace eα (FinNFA.loopConnectedRecNFA S (D.depFn eα) A)
      (D.traceImage {w | (w.map fun a => (eα a).val) ∈ A.accepts}) := by
  have hmat := D.kleeneMat_acceptsTrace eα hloop A.numStates (le_refl _)
  rw [D.acceptsTrace_iff]
  intro w
  let L : Language α := {w | (w.map fun a => (eα a).val) ∈ A.accepts}
  change D.toTrace w ∈ D.traceImage L ↔ _
  rw [D.mem_traceImage]
  simp only [FinNFA.loopConnectedRecNFA, FinNFA.mem_accepts_bigUnion,
    List.mem_flatMap, List.mem_map, FinNFA.mem_validInit, FinNFA.mem_validAccept]
  constructor
  · rintro ⟨u, huacc, htu⟩
    obtain ⟨p, hp, q, hq, hr⟩ := FinNFA.mem_accepts.mp huacc
    refine ⟨FinNFA.getNFAMat (FinNFA.kleeneMat S (D.depFn eα) A A.numStates) p q,
      ⟨p, ⟨hp, hr.lt_left⟩, q, ⟨hq, hr.lt_right⟩, rfl⟩, ?_⟩
    exact (D.acceptsTrace_iff.mp (hmat p hr.lt_left q hr.lt_right) w).mp
      ⟨u, htu, reach_imp_reachVia hr⟩
  · rintro ⟨B, ⟨p, ⟨hp, hplt⟩, q, ⟨hq, hqlt⟩, rfl⟩, hwB⟩
    obtain ⟨u, htu, hrv⟩ := (D.acceptsTrace_iff.mp (hmat p hplt q hqlt) w).mpr hwB
    exact ⟨u, FinNFA.mem_accepts.mpr ⟨p, hp, q, hq, reachVia_imp_reach hrv⟩, htu⟩

/-- Effective recognizability of loop-connected `ε`-NFAs (`[Kus07, Lemma 2.1]`,
`[MusP99, Prop. 5]`): if every loop `EpsReach ... q w q` has connected alphabet, then
`FinNFA.loopConnectedEpsRecNFA` accepts `tracePreimage [L(ℰ)]`. -/
theorem acceptsTrace_loopConnectedEpsRecNFA [DecidableRel D.rel]
    {S : ℕ} (eα : α ≃ Fin S)
    (numStates : ℕ) (init : List ℕ)
    (symTrans : List (ℕ × ℕ × ℕ)) (epsTrans : List (ℕ × ℕ)) (accept : List ℕ)
    (hloop : ∀ q (w : List α),
      FinNFA.EpsReach numStates symTrans epsTrans q (w.map fun a => (eα a).val) q →
      D.IsConnected (wordAlph w)) :
    D.AcceptsTrace eα
      (FinNFA.loopConnectedEpsRecNFA S (D.depFn eα) numStates init symTrans epsTrans accept)
      (D.traceImage {w |
        ∃ p ∈ init, ∃ q ∈ accept,
          FinNFA.EpsReach numStates symTrans epsTrans p (w.map fun a => (eα a).val) q}) := by
  have hloopA : ∀ q (w : List α),
      (FinNFA.ofEpsNFA numStates init symTrans epsTrans accept).Reach q
        (w.map fun a => (eα a).val) q →
      D.IsConnected (wordAlph w) := by
    intro q w hr
    cases w with
    | nil =>
      have hempty : wordAlph ([] : List α) = ∅ := by ext c; simp
      rw [hempty]
      exact D.isConnected_empty
    | cons a ws =>
      exact hloop q (a :: ws)
        (FinNFA.reach_ofEpsNFA_imp_epsReach numStates init symTrans epsTrans accept hr)
  have hrec := D.acceptsTrace_loopConnectedRecNFA eα hloopA
  have hlang : {w : List α |
      (w.map fun a => (eα a).val) ∈
        (FinNFA.ofEpsNFA numStates init symTrans epsTrans accept).accepts} =
      {w | ∃ p ∈ init, ∃ q ∈ accept,
        FinNFA.EpsReach numStates symTrans epsTrans p (w.map fun a => (eα a).val) q} := by
    ext w
    exact FinNFA.mem_accepts_ofEpsNFA numStates init symTrans epsTrans accept _
  simpa [FinNFA.loopConnectedEpsRecNFA, hlang] using hrec

end DependenceAlphabet

end Papers.arxiv_2507_15733

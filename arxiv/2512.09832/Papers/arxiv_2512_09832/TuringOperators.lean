module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Cipriani, Ekaterina Fokina,
   Matthew Harrison-Trainor, Liling Ko, Dino Rossegger, "Dichotomy results for classes of
   countable graphs", arXiv:2512.09832 (v2), https://arxiv.org/abs/2512.09832. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09832.Preliminaries
public import Papers.arxiv_2512_09832.GraphFormulaCode
public import TauCeti.Computability.SingleOracle.Evaln
public import TauCeti.SetTheory.Descriptive.BorelReducibility
public import Mathlib.Algebra.Order.Group.End

/-!
# Borel Reducibility, Computable Functors, and CBF/BBF Reducibility

This module formalizes Section 4's foundational reducibility notions from arXiv:2512.09832
("Dichotomy results for classes of countable graphs"):

- **Oracle & Turing operator infrastructure** built directly on `TauCeti.Oracle.Single.Code` and
  `TauCeti.Oracle.Single.Code.evaln`: oracle substitution (`substOracle`), `IsTuringOpOn`,
  bounded-prefix and `rfind'` combinators (`of_prefix`, `of_prefix_rfind`), and Borel measurability
  of every Turing operator (`measurable_totalEval`).
- **Atomic diagram encoding** (`atomicDiag`, `ofAtomicDiag`) for `RelationalConfiguration L ℕ` in
  any computably presented relational language `[L.IsRelational] [Encodable (Σ n, L.Relations n)]`.
- **Definitions 4.1–4.2**: `BorelReducibleClass` (reusing `TauCeti`'s `Setoid.BorelReducible` on
  `TauCeti.RelationalConfiguration.isoSetoid`) and `OnTopBorel`.
- **Definitions 4.4–4.7**: `ComputableFunctor`, `EffectiveIso`, `CBFReducible`, `OnTopCBF`,
  `BorelFunctor`, `BorelIso`, `BBFReducible`, `OnTopBBF`, along with transitivity, the hierarchy
  `CBF → BBF → Borel`, monotonicity, automorphism group preservation (`BBFReducible.autGroup_iso`),
  and Fact (b) (`cbfReducible_freeClass_compl`).
-/

public section

open FirstOrder FirstOrder.Language MeasureTheory SimpleGraph TauCeti
open TauCeti.RelationalConfiguration
open scoped Pointwise

namespace Papers.arxiv_2512_09832

/-! ### 1. Turing operators via `TauCeti.Oracle.Single.Code` -/

section TuringOperators

open TauCeti.Oracle.Single

/-- Substitute a single-oracle program `c₁` for every `oracle` instruction inside `c₂`. -/
def substOracle (c₁ : Code) : Code → Code
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .oracle => c₁
  | .pair cf cg => .pair (substOracle c₁ cf) (substOracle c₁ cg)
  | .comp cf cg => .comp (substOracle c₁ cf) (substOracle c₁ cg)
  | .prec cf cg => .prec (substOracle c₁ cf) (substOracle c₁ cg)
  | .rfind' cf => .rfind' (substOracle c₁ cf)

private theorem part_bind_some (a : ℕ) (f : ℕ → Part ℕ) :
    (Part.some a >>= f) = f a :=
  Part.ext fun y => by simp

private theorem pfun_bind_some (a : ℕ) (f : ℕ →. ℕ) :
    (Part.some a >>= f) = f a :=
  part_bind_some a f

private theorem part_pair_some (a b : ℕ) :
    (Nat.pair <$> Part.some a <*> Part.some b) = Part.some (Nat.pair a b) := by
  simp [Seq.seq, Part.map_eq_map]

/-- Evaluating `substOracle c₁ c₂` relative to `O` equals evaluating `c₂` relative to
`Code.eval O c₁`. -/
theorem eval_substOracle (O : ℕ →. ℕ) (c₁ c₂ : Code) :
    Code.eval O (substOracle c₁ c₂) = Code.eval (Code.eval O c₁) c₂ := by
  induction c₂ with
  | zero => funext n; simp [substOracle]
  | succ => funext n; simp [substOracle]
  | left => funext n; simp [substOracle]
  | right => funext n; simp [substOracle]
  | oracle => simp [substOracle]
  | pair cf cg ihf ihg =>
    funext n
    simp [substOracle, Code.eval_pair, ihf, ihg]
  | comp cf cg ihf ihg =>
    funext n
    simp [substOracle, Code.eval_comp, ihf, ihg]
  | prec cf cg ihf ihg =>
    funext n
    rw [← Nat.pair_unpair n]
    generalize n.unpair.1 = a
    generalize n.unpair.2 = m
    induction m with
    | zero =>
      simp [substOracle, Code.eval_prec_zero, ihf]
    | succ k ihk =>
      change Code.eval O (Code.prec (substOracle c₁ cf) (substOracle c₁ cg)) (Nat.pair a (k + 1)) =
        Code.eval (Code.eval O c₁) (Code.prec cf cg) (Nat.pair a (k + 1))
      rw [Code.eval_prec_succ, Code.eval_prec_succ]
      change (Code.eval O (substOracle c₁ (Code.prec cf cg)) (Nat.pair a k) >>= _) = _
      rw [ihk, ihg]
  | rfind' cf ih =>
    funext n
    rw [← Nat.pair_unpair n]
    change Code.eval O (Code.rfind' (substOracle c₁ cf)) (Nat.pair n.unpair.1 n.unpair.2) = _
    rw [Code.eval_rfind', Code.eval_rfind', ih]

/-- A partial Turing operator `c` made total by returning `0` on diverging inputs. -/
noncomputable def totalEval (c : Code) (O : ℕ → ℕ) (n : ℕ) : ℕ :=
  let _ := Classical.dec
  if h : (Code.eval (O : ℕ →. ℕ) c n).Dom then (Code.eval (O : ℕ →. ℕ) c n).get h else 0

/-- The set of total oracles on which `c` outputs `y` on input `n` is open in Baire space. -/
theorem isOpen_mem_eval (c : Code) (n y : ℕ) :
    IsOpen {O : ℕ → ℕ | y ∈ Code.eval (O : ℕ →. ℕ) c n} := by
  rw [isOpen_iff_forall_mem_open]
  intro O hO
  have hσ : ∀ z v, (fun z => some (O z)) z = some v ↔ v ∈ (O : ℕ →. ℕ) z := by
    intro z v
    simp [eq_comm]
  obtain ⟨k, d, hd, hdy⟩ := (Code.mem_eval_iff_exists_evaln hσ).mp hO
  refine ⟨⋂ z : Fin d.use, {O' : ℕ → ℕ | O' z = O z}, ?_, ?_, ?_⟩
  · intro O' hO'
    have heq : Set.EqOn (fun z => some (O z)) (fun z => some (O' z)) (Set.Iio d.use) := by
      intro z hz
      have hmem := Set.mem_iInter.mp hO' ⟨z, Set.mem_Iio.mp hz⟩
      exact congrArg some (Eq.symm hmem)
    have hd' := Code.evaln_eq_some_of_eqOn hd heq
    have hsound := Code.evaln_sound (O := (O' : ℕ →. ℕ)) hd' (by
      intro z _ v hv
      simp only [Option.some.injEq] at hv
      exact Part.mem_some_iff.mpr hv.symm)
    exact hdy ▸ hsound
  · refine isOpen_iInter_of_finite fun z => ?_
    have hpre : {O' : ℕ → ℕ | O' (z : ℕ) = O (z : ℕ)} =
        (fun O' : ℕ → ℕ => O' (z : ℕ)) ⁻¹' {O (z : ℕ)} := rfl
    rw [hpre]
    exact (isOpen_discrete ({O (z : ℕ)} : Set ℕ)).preimage (continuous_apply (z : ℕ))
  · exact Set.mem_iInter.mpr fun _ => rfl

/-- Helper: a function `f : Ω → ℕ` is measurable iff every singleton fibre `f ⁻¹' {y}` is
measurable. -/
theorem measurable_nat_of_singleton {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℕ}
    (hf : ∀ y : ℕ, MeasurableSet (f ⁻¹' {y})) : Measurable f := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion (Set.to_countable s) fun y _ => hf y

/-- For every program `c`, `totalEval c : (ℕ → ℕ) → (ℕ → ℕ)` is Borel measurable. -/
theorem measurable_totalEval (c : Code) : Measurable (totalEval c) := by
  refine measurable_pi_iff.mpr fun n => measurable_nat_of_singleton fun y => ?_
  by_cases hy : y = 0
  · subst hy
    have hEq : (fun O : ℕ → ℕ => totalEval c O n) ⁻¹' {0} =
        (⋃ y' : ℕ, {O : ℕ → ℕ | y' + 1 ∈ Code.eval (O : ℕ →. ℕ) c n})ᶜ := by
      ext O
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq, totalEval]
      split_ifs with hdom
      · constructor
        · rintro h0 ⟨y', hy'⟩
          have hget : (Code.eval (O : ℕ →. ℕ) c n).get hdom = y' + 1 :=
            Part.get_eq_of_mem hy' hdom
          omega
        · intro hnone
          by_contra hne
          have hpos : (Code.eval (O : ℕ →. ℕ) c n).get hdom ≠ 0 := hne
          obtain ⟨y', hy'⟩ : ∃ y', (Code.eval (O : ℕ →. ℕ) c n).get hdom = y' + 1 :=
            ⟨(Code.eval (O : ℕ →. ℕ) c n).get hdom - 1, by omega⟩
          exact hnone ⟨y', hy' ▸ Part.get_mem hdom⟩
      · constructor
        · rintro _ ⟨y', hy'⟩
          exact hdom (Part.dom_iff_mem.mpr ⟨y' + 1, hy'⟩)
        · intro _; rfl
    rw [hEq]
    exact (MeasurableSet.iUnion fun y' => (isOpen_mem_eval c n (y' + 1)).measurableSet).compl
  · have hEq : (fun O : ℕ → ℕ => totalEval c O n) ⁻¹' {y} =
        {O : ℕ → ℕ | y ∈ Code.eval (O : ℕ →. ℕ) c n} := by
      ext O
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, totalEval]
      split_ifs with hdom
      · constructor
        · intro h; exact h ▸ Part.get_mem hdom
        · intro h; exact Part.get_eq_of_mem h hdom
      · constructor
        · intro h; exact absurd h.symm hy
        · intro h; exact absurd (Part.dom_iff_mem.mpr ⟨y, h⟩) hdom
    rw [hEq]
    exact (isOpen_mem_eval c n y).measurableSet

/-- A map `Φ : (ℕ → ℕ) → (ℕ → ℕ)` is a **Turing operator on `S`** if there is a single-oracle
program `c` whose evaluation relative to any `O ∈ S` computes `Φ O` everywhere. -/
def IsTuringOpOn (S : Set (ℕ → ℕ)) (Φ : (ℕ → ℕ) → (ℕ → ℕ)) : Prop :=
  ∃ c : Code, ∀ O ∈ S, ∀ n, Code.eval (O : ℕ →. ℕ) c n = Part.some (Φ O n)

/-- A map `Φ : (ℕ → ℕ) → (ℕ → ℕ)` is a **total Turing operator** if it is a Turing operator on
all of `ℕ → ℕ`. -/
def IsTuringOp (Φ : (ℕ → ℕ) → (ℕ → ℕ)) : Prop :=
  IsTuringOpOn Set.univ Φ

theorem IsTuringOpOn.mono {S T : Set (ℕ → ℕ)} {Φ : (ℕ → ℕ) → (ℕ → ℕ)}
    (h : IsTuringOpOn T Φ) (hST : S ⊆ T) : IsTuringOpOn S Φ :=
  let ⟨c, hc⟩ := h
  ⟨c, fun O hO => hc O (hST hO)⟩

theorem IsTuringOp.toOn {S : Set (ℕ → ℕ)} {Φ : (ℕ → ℕ) → (ℕ → ℕ)}
    (h : IsTuringOp Φ) : IsTuringOpOn S Φ :=
  h.mono (Set.subset_univ S)

theorem IsTuringOpOn.congr {S : Set (ℕ → ℕ)} {Φ Ψ : (ℕ → ℕ) → (ℕ → ℕ)}
    (h : IsTuringOpOn S Φ) (heq : ∀ O ∈ S, ∀ n, Φ O n = Ψ O n) : IsTuringOpOn S Ψ :=
  let ⟨c, hc⟩ := h
  ⟨c, fun O hO n => by rw [← heq O hO n]; exact hc O hO n⟩

theorem IsTuringOp.congr {Φ Ψ : (ℕ → ℕ) → (ℕ → ℕ)}
    (h : IsTuringOp Φ) (heq : ∀ O n, Φ O n = Ψ O n) : IsTuringOp Ψ :=
  IsTuringOpOn.congr h (fun O _ n => heq O n)

theorem IsTuringOpOn.id (S : Set (ℕ → ℕ)) : IsTuringOpOn S id :=
  ⟨Code.oracle, fun _ _ _ => by simp⟩

theorem IsTuringOpOn.comp {S T : Set (ℕ → ℕ)} {Φ Ψ : (ℕ → ℕ) → (ℕ → ℕ)}
    (hΨ : IsTuringOpOn T Ψ) (hΦ : IsTuringOpOn S Φ) (hmap : ∀ O ∈ S, Φ O ∈ T) :
    IsTuringOpOn S (Ψ ∘ Φ) := by
  obtain ⟨c₁, hc₁⟩ := hΦ
  obtain ⟨c₂, hc₂⟩ := hΨ
  refine ⟨substOracle c₁ c₂, fun O hO n => ?_⟩
  have heq : Code.eval (O : ℕ →. ℕ) c₁ = (Φ O : ℕ →. ℕ) := funext fun k => hc₁ O hO k
  rw [eval_substOracle, heq]
  exact hc₂ (Φ O) (hmap O hO) n

/-- Every Turing operator on `S` agrees on `S` with a globally Borel measurable map
`(ℕ → ℕ) → (ℕ → ℕ)`. -/
theorem IsTuringOpOn.exists_measurable_eqOn {S : Set (ℕ → ℕ)} {Φ : (ℕ → ℕ) → (ℕ → ℕ)}
    (h : IsTuringOpOn S Φ) :
    ∃ Ψ : (ℕ → ℕ) → (ℕ → ℕ), Measurable Ψ ∧ ∀ O ∈ S, Ψ O = Φ O := by
  obtain ⟨c, hc⟩ := h
  refine ⟨totalEval c, measurable_totalEval c, fun O hO => funext fun n => ?_⟩
  simp [totalEval, hc O hO n]

/-- Every ordinary computable function `f : ℕ → ℕ` lifts to a query-free single-oracle `Code`. -/
theorem exists_code_of_computable {f : ℕ → ℕ} (hf : Computable f) :
    ∃ c : Code, ∀ (O : ℕ →. ℕ) n, Code.eval O c n = Part.some (f n) := by
  obtain ⟨c, hc⟩ := Code.exists_forall_eval_eq_of_partrec (Partrec.nat_iff.mp hf)
  exact ⟨c, fun O n => by rw [hc O]; rfl⟩

/-- Every ordinary computable function `f : ℕ → ℕ` yields a constant Turing operator. -/
theorem IsTuringOp.const_of_computable {f : ℕ → ℕ} (hf : Computable f) :
    IsTuringOp (fun _ => f) := by
  obtain ⟨c, hc⟩ := exists_code_of_computable hf
  exact ⟨c, fun O _ n => hc (O : ℕ →. ℕ) n⟩

/-- Pointwise post-composition of a Turing operator with a computable function. -/
theorem IsTuringOpOn.postcomp_computable {S : Set (ℕ → ℕ)} {Φ : (ℕ → ℕ) → (ℕ → ℕ)}
    {f : ℕ → ℕ} (hf : Computable f) (hΦ : IsTuringOpOn S Φ) :
    IsTuringOpOn S (fun O n => f (Φ O n)) := by
  obtain ⟨c, hc⟩ := hΦ
  obtain ⟨cf, hcf⟩ := exists_code_of_computable hf
  exact ⟨Code.comp cf c, fun O hO n => by
    rw [Code.eval_comp, hc O hO n, pfun_bind_some, hcf]⟩

/-- Pointwise pre-composition of a Turing operator's input with a computable function. -/
theorem IsTuringOpOn.precomp_computable {S : Set (ℕ → ℕ)} {Φ : (ℕ → ℕ) → (ℕ → ℕ)}
    {f : ℕ → ℕ} (hf : Computable f) (hΦ : IsTuringOpOn S Φ) :
    IsTuringOpOn S (fun O n => Φ O (f n)) := by
  obtain ⟨c, hc⟩ := hΦ
  obtain ⟨cf, hcf⟩ := exists_code_of_computable hf
  exact ⟨Code.comp c cf, fun O hO n => by
    rw [Code.eval_comp, hcf, pfun_bind_some, hc O hO (f n)]⟩

/-- Pairing two Turing operators pointwise via `Nat.pair`. -/
theorem IsTuringOpOn.pair {S : Set (ℕ → ℕ)} {Φ Ψ : (ℕ → ℕ) → (ℕ → ℕ)}
    (hΦ : IsTuringOpOn S Φ) (hΨ : IsTuringOpOn S Ψ) :
    IsTuringOpOn S (fun O n => Nat.pair (Φ O n) (Ψ O n)) := by
  obtain ⟨cf, hcf⟩ := hΦ
  obtain ⟨cg, hcg⟩ := hΨ
  exact ⟨Code.pair cf cg, fun O hO n => by
    rw [Code.eval_pair, hcf O hO n, hcg O hO n, part_pair_some]⟩

/-- Composing the outputs of two Turing operators pointwise: `n ↦ Φ O (Ψ O n)`. -/
theorem IsTuringOpOn.eval_comp {S : Set (ℕ → ℕ)} {Φ Ψ : (ℕ → ℕ) → (ℕ → ℕ)}
    (hΦ : IsTuringOpOn S Φ) (hΨ : IsTuringOpOn S Ψ) :
    IsTuringOpOn S (fun O n => Φ O (Ψ O n)) := by
  obtain ⟨cf, hcf⟩ := hΦ
  obtain ⟨cg, hcg⟩ := hΨ
  exact ⟨Code.comp cf cg, fun O hO n => by
    rw [Code.eval_comp, hcg O hO n, pfun_bind_some, hcf O hO (Ψ O n)]⟩

private theorem computable_unpair_left : Computable (fun n : ℕ => n.unpair.1) :=
  (Primrec.fst.comp Primrec.unpair).to_comp

private theorem computable_unpair_right : Computable (fun n : ℕ => n.unpair.2) :=
  (Primrec.snd.comp Primrec.unpair).to_comp

/-- Reading the encoded prefix `(List.range m).map O` as a single-oracle `Code`. -/
theorem exists_code_prefix :
    ∃ c : Code, ∀ (O : ℕ → ℕ) (m : ℕ),
      Code.eval (O : ℕ →. ℕ) c m = Part.some (Encodable.encode ((List.range m).map O)) := by
  have hstep_comp : Computable (fun p : ℕ =>
      Encodable.encode (Denumerable.ofNat (List ℕ) p.unpair.1 ++ [p.unpair.2])) :=
    ((Primrec.encode (α := List ℕ)).comp
      (Primrec.list_append.comp
        ((Primrec.ofNat (List ℕ)).comp (Primrec.fst.comp Primrec.unpair))
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const [])))).to_comp
  obtain ⟨cstep, hcstep⟩ := exists_code_of_computable hstep_comp
  obtain ⟨cbase, hcbase⟩ := exists_code_of_computable
    (Computable.const (Encodable.encode ([] : List ℕ)) : Computable (fun _ : ℕ => _))
  let cgetk : Code := Code.comp Code.left Code.right
  let cgetprev : Code := Code.comp Code.right Code.right
  let cg : Code := Code.comp cstep (Code.pair cgetprev (Code.comp Code.oracle cgetk))
  let cprec : Code := Code.prec cbase cg
  obtain ⟨cid, hcid⟩ := exists_code_of_computable (Computable.id : Computable (fun n : ℕ => n))
  refine ⟨Code.comp cprec (Code.pair Code.zero cid), fun O m => ?_⟩
  have hrec : ∀ k, Code.eval (O : ℕ →. ℕ) cprec (Nat.pair 0 k) =
      Part.some (Encodable.encode ((List.range k).map O)) := by
    intro k
    induction k with
    | zero =>
      simp [cprec, Code.eval_prec_zero, hcbase]
    | succ k ih =>
      rw [show cprec = Code.prec cbase cg from rfl, Code.eval_prec_succ]
      change Code.eval (O : ℕ →. ℕ) cprec (Nat.pair 0 k) >>= _ = _
      rw [ih, part_bind_some]
      rw [show cg = Code.comp cstep (Code.pair cgetprev (Code.comp Code.oracle cgetk)) from rfl,
        Code.eval_comp, Code.eval_pair,
        show cgetprev = Code.comp Code.right Code.right from rfl,
        show cgetk = Code.comp Code.left Code.right from rfl,
        Code.eval_comp, Code.eval_comp, Code.eval_comp, Code.eval_right, pfun_bind_some,
        Code.eval_right, pfun_bind_some, Code.eval_left, pfun_bind_some, Code.eval_oracle]
      simp only [Nat.unpair_pair]
      have hO : (O : ℕ →. ℕ) k = Part.some (O k) := rfl
      rw [hO, part_pair_some, pfun_bind_some, hcstep]
      simp [Nat.unpair_pair, List.range_succ]
  rw [Code.eval_comp, Code.eval_pair, Code.eval_zero, hcid, part_pair_some, pfun_bind_some]
  exact hrec m

/-- **Bounded-prefix Turing operator**: if `B : ℕ → ℕ` and `g : ℕ × List ℕ → ℕ` are computable,
then `O ↦ (n ↦ g (n, (List.range (B n)).map O))` is a total Turing operator. -/
theorem IsTuringOp.of_prefix {B : ℕ → ℕ} {g : ℕ × List ℕ → ℕ}
    (hB : Computable B) (hg : Computable g) :
    IsTuringOp (fun O n => g (n, (List.range (B n)).map O)) := by
  obtain ⟨cpref, hcpref⟩ := exists_code_prefix
  obtain ⟨cB, hcB⟩ := exists_code_of_computable hB
  obtain ⟨cid, hcid⟩ := exists_code_of_computable (Computable.id : Computable (fun n : ℕ => n))
  have hg' : Computable (fun p : ℕ => g (p.unpair.1, Denumerable.ofNat (List ℕ) p.unpair.2)) :=
    hg.comp (Computable.pair computable_unpair_left
      ((Primrec.ofNat (List ℕ)).to_comp.comp computable_unpair_right))
  obtain ⟨cg, hcg⟩ := exists_code_of_computable hg'
  refine ⟨Code.comp cg (Code.pair cid (Code.comp cpref cB)), fun O _ n => ?_⟩
  rw [Code.eval_comp, Code.eval_pair, hcid, Code.eval_comp, hcB, pfun_bind_some, hcpref,
    part_pair_some, pfun_bind_some, hcg]
  simp [Nat.unpair_pair]

/-- **Unbounded-search (`rfind'`) Turing operator**: if `Φ : (ℕ → ℕ) → ℕ → ℕ` is a Turing operator
on `S` such that for every `O ∈ S` and `a`, there exists `m` with `Φ O (Nat.pair a m) = 0`, then
`O ↦ (a ↦ Nat.find ...)` is a Turing operator on `S`. -/
theorem IsTuringOpOn.rfind {S : Set (ℕ → ℕ)} {Φ : (ℕ → ℕ) → (ℕ → ℕ)}
    (hΦ : IsTuringOpOn S Φ)
    (htot : ∀ O ∈ S, ∀ a, ∃ m, Φ O (Nat.pair a m) = 0) :
    IsTuringOpOn S (fun O a =>
      let _ := Classical.dec
      if h : ∃ m, Φ O (Nat.pair a m) = 0 then Nat.find h else 0) := by
  obtain ⟨cf, hcf⟩ := hΦ
  obtain ⟨cid, hcid⟩ := exists_code_of_computable (Computable.id : Computable (fun n : ℕ => n))
  refine ⟨Code.comp (Code.rfind' cf) (Code.pair cid Code.zero), fun O hO a => ?_⟩
  have ha := htot O hO a
  rw [Code.eval_comp, Code.eval_pair, hcid, Code.eval_zero, part_pair_some, pfun_bind_some]
  simp only [id_eq, Code.eval_rfind', Nat.add_zero]
  let p : ℕ →. Bool := fun n => Part.some (decide (Φ O (Nat.pair a n) = 0))
  have hfun :
      (fun n : ℕ => (fun m => decide (m = 0)) <$> Code.eval (↑O) cf (Nat.pair a n)) = p := by
    funext n
    rw [hcf O hO (Nat.pair a n)]
    rfl
  rw [hfun]
  have hfind : Nat.rfind p = Part.some (Nat.find ha) := by
    refine Part.ext fun m => ?_
    rw [Nat.mem_rfind]
    simp only [Part.mem_some_iff]
    constructor
    · rintro ⟨hm0, hlt⟩
      have hm0' : Φ O (Nat.pair a m) = 0 := by
        simpa [p, eq_comm] using hm0
      refine ((Nat.find_eq_iff ha).mpr ⟨hm0', fun k hk => ?_⟩).symm
      have hk' := hlt hk
      simpa [p, eq_comm] using hk'
    · rintro rfl
      refine ⟨?_, fun {k} hk => ?_⟩
      · simpa [p, eq_comm] using Nat.find_spec ha
      · simpa [p, eq_comm] using Nat.find_min ha hk
  rw [hfind, Part.map_some]
  simp only [ha, ↓reduceDIte]
  congr 1
  refine (@Nat.find_eq_iff (Nat.find ha) (fun m => Φ O (Nat.pair a m) = 0)
    (fun m => Classical.dec _) ha).mpr ?_ |>.symm
  exact ⟨Nat.find_spec ha, fun k hk => Nat.find_min ha hk⟩

/-- Combined bounded-prefix search: if `B : ℕ × ℕ → ℕ` and `P : ℕ × ℕ × List ℕ → Bool` are
computable and for all `O ∈ S` and `a`, `∃ m, P (a, m, (List.range (B (a, m))).map O) = true`,
then the minimal `m` is computed by a Turing operator on `S`. -/
theorem IsTuringOpOn.of_prefix_rfind {S : Set (ℕ → ℕ)}
    {B : ℕ × ℕ → ℕ} {P : ℕ × ℕ × List ℕ → Bool}
    (hB : Computable B) (hP : Computable P)
    (htot : ∀ O ∈ S, ∀ a, ∃ m, P (a, m, (List.range (B (a, m))).map O) = true) :
    IsTuringOpOn S (fun O a =>
      let _ := Classical.dec
      if h : ∃ m, P (a, m, (List.range (B (a, m))).map O) = true then Nat.find h else 0) := by
  have hB' : Computable (fun p : ℕ => B p.unpair) := hB.comp Primrec.unpair.to_comp
  have hg' : Computable (fun q : ℕ × List ℕ =>
      if P (q.1.unpair.1, q.1.unpair.2, q.2) then 0 else 1) := by
    have hp : Computable (fun q : ℕ × List ℕ => P (q.1.unpair.1, q.1.unpair.2, q.2)) :=
      hP.comp (Computable.pair
        (computable_unpair_left.comp Computable.fst)
        (Computable.pair (computable_unpair_right.comp Computable.fst) Computable.snd))
    exact (Computable.cond hp (Computable.const 0) (Computable.const 1)).of_eq fun q => by
      cases P (q.1.unpair.1, q.1.unpair.2, q.2) <;> rfl
  have hΦ : IsTuringOpOn S (fun O p =>
      if P (p.unpair.1, p.unpair.2, (List.range (B p.unpair)).map O) then 0 else 1) :=
    (IsTuringOp.of_prefix hB' hg').toOn
  have htot' : ∀ O ∈ S, ∀ a, ∃ m,
      (if P ((Nat.pair a m).unpair.1, (Nat.pair a m).unpair.2,
        (List.range (B (Nat.pair a m).unpair)).map O) then 0 else 1) = 0 := by
    intro O hO a
    obtain ⟨m, hm⟩ := htot O hO a
    exact ⟨m, by simp [hm]⟩
  refine (hΦ.rfind htot').congr fun O hO a => ?_
  have h1 := htot O hO a
  have h2 := htot' O hO a
  simp only [h1, h2, ↓reduceDIte]
  congr 1
  ext m
  simp

/-! ### 2. Oracle joins -/

/-- Interleaving join of two oracles `O₁ ⊕ O₂`: even coordinates hold `O₁`, odd coordinates
hold `O₂`. -/
def join2 (O₁ O₂ : ℕ → ℕ) : ℕ → ℕ :=
  fun n => if n % 2 = 0 then O₁ (n / 2) else O₂ (n / 2)

/-- Three-way oracle join `O₁ ⊕ (O₂ ⊕ O₃)`. -/
def join3 (O₁ O₂ O₃ : ℕ → ℕ) : ℕ → ℕ :=
  join2 O₁ (join2 O₂ O₃)

@[simp]
theorem join2_even (O₁ O₂ : ℕ → ℕ) (n : ℕ) : join2 O₁ O₂ (2 * n) = O₁ n := by
  simp [join2]

@[simp]
theorem join2_odd (O₁ O₂ : ℕ → ℕ) (n : ℕ) : join2 O₁ O₂ (2 * n + 1) = O₂ n := by
  simp only [join2, Nat.mul_add_mod, Nat.one_mod, one_ne_zero, ↓reduceIte]
  congr 1
  omega

@[simp]
theorem join3_proj1 (O₁ O₂ O₃ : ℕ → ℕ) (n : ℕ) : join3 O₁ O₂ O₃ (2 * n) = O₁ n := by
  simp [join3]

@[simp]
theorem join3_proj2 (O₁ O₂ O₃ : ℕ → ℕ) (n : ℕ) :
    join3 O₁ O₂ O₃ (2 * (2 * n) + 1) = O₂ n := by
  simp [join3]

@[simp]
theorem join3_proj3 (O₁ O₂ O₃ : ℕ → ℕ) (n : ℕ) :
    join3 O₁ O₂ O₃ (2 * (2 * n + 1) + 1) = O₃ n := by
  simp [join3]

theorem measurable_join2 {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℕ → ℕ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun ω => join2 (f ω) (g ω)) := by
  refine measurable_pi_iff.mpr fun n => ?_
  dsimp only [join2]
  split_ifs
  · exact (measurable_pi_apply (n / 2)).comp hf
  · exact (measurable_pi_apply (n / 2)).comp hg

theorem measurable_join3 {Ω : Type*} [MeasurableSpace Ω] {f g h : Ω → ℕ → ℕ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun ω => join3 (f ω) (g ω) (h ω)) :=
  measurable_join2 hf (measurable_join2 hg hh)

theorem IsTuringOp.fst_join2 : IsTuringOp (fun O n => O (2 * n)) :=
  (IsTuringOpOn.id Set.univ).precomp_computable
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id)

theorem IsTuringOp.snd_join2 : IsTuringOp (fun O n => O (2 * n + 1)) :=
  (IsTuringOpOn.id Set.univ).precomp_computable
    (Primrec.succ.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id))

theorem IsTuringOpOn.join2 {S : Set (ℕ → ℕ)} {Φ Ψ : (ℕ → ℕ) → (ℕ → ℕ)}
    (hΦ : IsTuringOpOn S Φ) (hΨ : IsTuringOpOn S Ψ) :
    IsTuringOpOn S (fun O => join2 (Φ O) (Ψ O)) := by
  obtain ⟨c₀, hc₀⟩ := hΦ
  obtain ⟨c₁, hc₁⟩ := hΨ
  obtain ⟨chalf, hchalf⟩ := exists_code_of_computable
    (Primrec.nat_div.to_comp.comp Computable.id (Computable.const 2))
  obtain ⟨cmod, hcmod⟩ := exists_code_of_computable
    (Primrec.nat_mod.to_comp.comp Computable.id (Computable.const 2))
  obtain ⟨cid, hcid⟩ := exists_code_of_computable (Computable.id : Computable (fun n : ℕ => n))
  let cbase : Code := Code.comp c₀ chalf
  let cstep : Code := Code.comp c₁ (Code.comp chalf Code.left)
  refine ⟨Code.comp (Code.prec cbase cstep) (Code.pair cid cmod), fun O hO n => ?_⟩
  rw [Code.eval_comp, Code.eval_pair, hcid, hcmod, part_pair_some, pfun_bind_some]
  by_cases hmod : n % 2 = 0
  · simp only [id_eq, hmod, Code.eval_prec_zero, cbase, Code.eval_comp, hchalf, pfun_bind_some,
      hc₀ O hO (n / 2), Papers.arxiv_2512_09832.join2, ↓reduceIte]
  · have hmod1 : n % 2 = 1 := by omega
    simp only [id_eq, hmod1, Code.eval_prec_succ, Code.eval_prec_zero, cbase, cstep, Code.eval_comp,
      hchalf, pfun_bind_some, part_bind_some, hc₀ O hO (n / 2), Code.eval_left, Nat.unpair_pair,
      hc₁ O hO (n / 2), Papers.arxiv_2512_09832.join2, one_ne_zero, ↓reduceIte]

theorem IsTuringOpOn.join3 {S : Set (ℕ → ℕ)} {Φ₁ Φ₂ Φ₃ : (ℕ → ℕ) → (ℕ → ℕ)}
    (h₁ : IsTuringOpOn S Φ₁) (h₂ : IsTuringOpOn S Φ₂) (h₃ : IsTuringOpOn S Φ₃) :
    IsTuringOpOn S (fun O => join3 (Φ₁ O) (Φ₂ O) (Φ₃ O)) :=
  h₁.join2 (h₂.join2 h₃)

theorem IsTuringOp.proj1_join3 : IsTuringOp (fun O n => O (2 * n)) :=
  IsTuringOp.fst_join2

theorem IsTuringOp.proj2_join3 : IsTuringOp (fun O n => O (2 * (2 * n) + 1)) :=
  IsTuringOp.fst_join2.comp IsTuringOp.snd_join2 (fun _ _ => Set.mem_univ _)

theorem IsTuringOp.proj3_join3 : IsTuringOp (fun O n => O (2 * (2 * n + 1) + 1)) :=
  IsTuringOp.snd_join2.comp IsTuringOp.snd_join2 (fun _ _ => Set.mem_univ _)

/-- Inverting a bijection `f : ℕ → ℕ` via unbounded search is a Turing operator. -/
theorem IsTuringOpOn.inv_perm {S : Set (ℕ → ℕ)} {Φ : (ℕ → ℕ) → (ℕ → ℕ)}
    (hΦ : IsTuringOpOn S Φ) (hbij : ∀ O ∈ S, Function.Bijective (Φ O)) :
    IsTuringOpOn S (fun O y =>
      let _ := Classical.dec
      if h : ∃ x, Φ O x = y then Nat.find h else 0) := by
  have hdiff : Computable (fun p : ℕ => if p.unpair.1 = p.unpair.2 then 0 else 1) :=
    (Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))
      (Primrec.const 0) (Primrec.const 1)).to_comp
  have h1 : IsTuringOpOn S (fun O p => p.unpair.1) :=
    (IsTuringOp.const_of_computable computable_unpair_left).toOn
  have h2 : IsTuringOpOn S (fun O p => Φ O p.unpair.2) :=
    hΦ.precomp_computable computable_unpair_right
  have htest : IsTuringOpOn S (fun O p => if p.unpair.1 = Φ O p.unpair.2 then 0 else 1) :=
    ((h1.pair h2).postcomp_computable hdiff).congr fun O _ p => by simp
  have htot : ∀ O ∈ S, ∀ y, ∃ x,
      (if (Nat.pair y x).unpair.1 = Φ O (Nat.pair y x).unpair.2 then 0 else 1) = 0 := by
    intro O hO y
    obtain ⟨x, hx⟩ := (hbij O hO).2 y
    exact ⟨x, by simp [hx]⟩
  refine (htest.rfind htot).congr fun O hO y => ?_
  have h1' : ∃ x, Φ O x = y := (hbij O hO).2 y
  have h2' := htot O hO y
  simp only [h1', h2', ↓reduceDIte]
  congr 1
  ext x
  simp [eq_comm]

end TuringOperators

/-! ### 3. Atomic diagrams of `RelationalConfiguration L ℕ` -/

section AtomicDiag

variable {L : Language.{0, 0}}

/-- Explicit code of an atom `atom R x` as `Nat.pair (encode ⟨n, R⟩) (encode (List.ofFn x))`.
Using `List.ofFn x : List ℕ` (which is `Primcodable`) ensures that tuple extraction and permutation
reindexing are uniformly primitive recursive across all relational vocabularies. -/
def atomCodeOf [Encodable (Σ n, L.Relations n)] {n : ℕ} (R : L.Relations n) (x : Fin n → ℕ) : ℕ :=
  Nat.pair (Encodable.encode (⟨n, R⟩ : Σ m, L.Relations m))
    (Encodable.encode (List.ofFn x))

/-- The atomic diagram `D(c) : ℕ → ℕ` of a relational configuration `c` on `ℕ`: returns `1` at
`atomCodeOf R x` when `c.eval (atom R x) = true`, and `0` otherwise. -/
def atomicDiag [Encodable (Σ n, L.Relations n)] (c : RelationalConfiguration L ℕ) : ℕ → ℕ :=
  fun k =>
    match Encodable.decode₂ (Σ n, L.Relations n) k.unpair.1 with
    | some ⟨n, R⟩ =>
      let l := Denumerable.ofNat (List ℕ) k.unpair.2
      if h : l.length = n then
        if c.eval (atom R (fun i => l[i.1]'(h ▸ i.2))) then 1 else 0
      else 0
    | none => 0

/-- Recover a relational configuration on `ℕ` from its atomic diagram `O : ℕ → ℕ`. -/
noncomputable def ofAtomicDiag [L.IsRelational] [Encodable (Σ n, L.Relations n)] (O : ℕ → ℕ) :
    RelationalConfiguration L ℕ :=
  let _ : L.Structure ℕ :=
    { funMap := fun f _ => (IsEmpty.false f).elim
      RelMap := fun {_} R x => O (atomCodeOf R x) ≠ 0 }
  ofStructure L ℕ

@[simp]
theorem eval_ofAtomicDiag [L.IsRelational] [Encodable (Σ n, L.Relations n)]
    (O : ℕ → ℕ) {n : ℕ} (R : L.Relations n) (x : Fin n → ℕ) :
    (ofAtomicDiag (L := L) O).eval (atom R x) = decide (O (atomCodeOf R x) ≠ 0) := by
  unfold ofAtomicDiag
  rw [@eval_ofStructure L ℕ
    { funMap := fun f _ => (IsEmpty.false f).elim
      RelMap := fun {_} R x => O (atomCodeOf R x) ≠ 0 } _ R x]
  simp

@[simp]
theorem atomicDiag_atomCodeOf [Encodable (Σ n, L.Relations n)]
    (c : RelationalConfiguration L ℕ) {n : ℕ} (R : L.Relations n) (x : Fin n → ℕ) :
    atomicDiag c (atomCodeOf R x) = if c.eval (atom R x) then 1 else 0 := by
  simp only [atomicDiag, atomCodeOf, Nat.unpair_pair, Encodable.decode₂_encode,
    Denumerable.ofNat_encode, List.length_ofFn, ↓reduceDIte]
  have hfun : (fun i : Fin n => (List.ofFn x)[i.1]'(by simp)) = x := by
    ext i; simp
  rw [hfun]

/-- The natural-number code of the unique graph relation `⟨2, Language.adj⟩`. -/
def graphAdjRelCode : ℕ :=
  Encodable.encode (⟨2, Language.adj⟩ : Σ n, Language.graph.Relations n)

theorem decode₂_graphRelations_eq (m : ℕ) :
    Encodable.decode₂ (Σ n, Language.graph.Relations n) m =
      if m = graphAdjRelCode then some ⟨2, Language.adj⟩ else none := by
  by_cases hm : m = graphAdjRelCode
  · subst hm
    simp [graphAdjRelCode]
  · simp only [hm, ↓reduceIte]
    cases h : Encodable.decode₂ (Σ n, Language.graph.Relations n) m with
    | none => rfl
    | some p =>
      exfalso
      have hp : p = ⟨2, Language.adj⟩ :=
        graphRelationsEquivUnit.injective (Subsingleton.elim _ _)
      subst hp
      exact hm (Encodable.decode₂_eq_some.mp h).symm

theorem atomCodeOf_adj (u v : ℕ) :
    atomCodeOf (L := Language.graph) Language.adj ![u, v] =
      Nat.pair graphAdjRelCode (Encodable.encode ([u, v] : List ℕ)) := by
  simp [atomCodeOf, graphAdjRelCode, List.ofFn_succ]

theorem atomicDiag_graph_eq (c : RelationalConfiguration Language.graph ℕ) (k : ℕ) :
    atomicDiag c k =
      if k.unpair.1 = graphAdjRelCode then
        match Denumerable.ofNat (List ℕ) k.unpair.2 with
        | [u, v] => if c.eval (atom Language.adj ![u, v]) then 1 else 0
        | _ => 0
      else 0 := by
  dsimp only [atomicDiag]
  rw [decode₂_graphRelations_eq]
  by_cases h0 : k.unpair.1 = graphAdjRelCode
  · simp only [h0, ↓reduceIte]
    have haux : ∀ l : List ℕ,
        (if h : l.length = 2 then
          if c.eval (atom Language.adj (fun i : Fin 2 => l[i.1]'(by omega))) then 1 else 0
        else 0) =
        match l with
        | [u, v] => if c.eval (atom Language.adj ![u, v]) then 1 else 0
        | _ => 0 := by
      rintro (_ | ⟨u, _ | ⟨v, _ | ⟨w, t⟩⟩⟩)
      · simp
      · simp
      · have hvec : (fun i : Fin 2 => ([u, v] : List ℕ)[i.1]'(by simp; omega)) = ![u, v] := by
          ext i; fin_cases i <;> rfl
        simp only [List.length_cons, List.length_nil, ↓reduceDIte, hvec]
      · simp
    exact haux (Denumerable.ofNat (List ℕ) k.unpair.2)
  · simp [h0]

/-- For every simple-graph configuration `c`, evaluating `atom Language.adj ![u, v]` agrees with
evaluating `adjAtom u v`. -/
theorem eval_atom_adj_eq_adjAtom_of_isSimpleGraph {V : Type*}
    {c : RelationalConfiguration Language.graph V} (hc : IsSimpleGraph c) (u v : V) :
    c.eval (atom Language.adj ![u, v]) = c.eval (adjAtom u v) := by
  classical
  have hcG : (c.toSimpleGraph hc).toRelationalConfiguration = c := by
    ext a
    induction a using Atom.induction_adjAtom with
    | h x y =>
      rw [SimpleGraph.eval_toRelationalConfiguration_adjAtom, toSimpleGraph_adj]
      cases c.eval (adjAtom x y) <;> simp
  rw [← hcG, Bool.eq_iff_iff, SimpleGraph.eval_toRelationalConfiguration_adjAtom,
    decide_eq_true_eq, ← toStructure_relMap, SimpleGraph.toStructure_toRelationalConfiguration]
  rfl

theorem atomicDiag_eq_zero_or_one [Encodable (Σ n, L.Relations n)]
    (c : RelationalConfiguration L ℕ) (k : ℕ) :
    atomicDiag c k = 0 ∨ atomicDiag c k = 1 := by
  dsimp only [atomicDiag]
  cases Encodable.decode₂ (Σ n, L.Relations n) k.unpair.1 with
  | none => exact .inl rfl
  | some p =>
    rcases p with ⟨n, R⟩
    dsimp only
    split_ifs <;> simp

/-- Under any permutation `f : Equiv.Perm ℕ`, `f • c = d` implies that `atomicDiag c` at
`Nat.pair r (encode l)` equals `atomicDiag d` at `Nat.pair r (encode (l.map f))` for ALL `r` and
ALL lists `l : List ℕ` (valid or invalid). -/
theorem atomicDiag_smul_eq [Encodable (Σ n, L.Relations n)]
    {c d : RelationalConfiguration L ℕ} {f : Equiv.Perm ℕ} (hf : f • c = d)
    (r : ℕ) (l : List ℕ) :
    atomicDiag c (Nat.pair r (Encodable.encode l)) =
      atomicDiag d (Nat.pair r (Encodable.encode (l.map f))) := by
  simp only [atomicDiag, Nat.unpair_pair, Denumerable.ofNat_encode]
  cases Encodable.decode₂ (Σ n, L.Relations n) r with
  | none => rfl
  | some p =>
    rcases p with ⟨n, R⟩
    dsimp only
    simp only [List.length_map]
    by_cases h : l.length = n
    · simp only [h, ↓reduceDIte]
      have hev := congrArg (fun e : RelationalConfiguration L ℕ =>
        e.eval (atom R fun i : Fin n => (l.map f)[i.1]'(by rw [List.length_map, h]; exact i.2))) hf
      rw [eval_perm_smul, Atom.map_atom] at hev
      have harg : (⇑(Equiv.symm f) ∘ fun i : Fin n =>
          (l.map f)[i.1]'(by rw [List.length_map, h]; exact i.2)) =
          fun i : Fin n => l[i.1]'(h ▸ i.2) := by
        ext i
        simp [Function.comp_apply]
      rw [harg] at hev
      rw [hev]
    · simp only [h, ↓reduceDIte]

@[simp]
theorem ofAtomicDiag_atomicDiag [L.IsRelational] [Encodable (Σ n, L.Relations n)]
    (c : RelationalConfiguration L ℕ) :
    ofAtomicDiag (atomicDiag c) = c := by
  ext a
  induction a using Atom.induction_atom with
  | h R x =>
    rw [eval_ofAtomicDiag, atomicDiag_atomCodeOf]
    cases c.eval (atom R x) <;> rfl

theorem atomicDiag_injective [L.IsRelational] [Encodable (Σ n, L.Relations n)] :
    Function.Injective (atomicDiag (L := L)) :=
  Function.LeftInverse.injective ofAtomicDiag_atomicDiag

theorem measurable_atomicDiag [Encodable (Σ n, L.Relations n)] :
    Measurable (atomicDiag (L := L)) := by
  refine measurable_pi_iff.mpr fun k => ?_
  dsimp only [atomicDiag]
  cases Encodable.decode₂ (Σ n, L.Relations n) k.unpair.1 with
  | none => exact measurable_const
  | some p =>
    rcases p with ⟨n, R⟩
    dsimp only
    split_ifs with h
    · exact (measurable_of_countable (fun b : Bool => if b then (1 : ℕ) else 0)).comp
        (measurable_eval (atom R fun i => (Denumerable.ofNat (List ℕ) k.unpair.2)[i.1]'(h ▸ i.2)))
    · exact measurable_const

theorem measurable_ofAtomicDiag [L.IsRelational] [Encodable (Σ n, L.Relations n)] :
    Measurable (ofAtomicDiag (L := L)) := by
  rw [RelationalConfiguration.measurable_iff]
  intro a
  induction a using Atom.induction_atom with
  | h R x =>
    simp only [eval_ofAtomicDiag]
    exact (measurable_of_countable (fun n : ℕ => decide (n ≠ 0))).comp
      (measurable_pi_apply (X := fun _ : ℕ => ℕ) (atomCodeOf R x))

end AtomicDiag

/-! ### 4. Borel reducibility and `OnTopBorel` (Definitions 4.1–4.2) -/

section BorelReducibilityDefs

variable {L₁ L₂ L₃ : Language.{0, 0}} [L₁.IsRelational] [L₂.IsRelational] [L₃.IsRelational]

/-- The isomorphism setoid restricted to a class `C` of countable relational configurations. -/
def isoSetoidOn (C : Set (RelationalConfiguration L₁ ℕ)) : Setoid C :=
  (isoSetoid L₁ ℕ).comap Subtype.val

/-- **Definition 4.1 (`BorelReducibleClass`)**: A class `C` of countable `L₁`-structures is Borel
reducible to a class `D` of countable `L₂`-structures if there is a Borel map `f : C → D` such that
`A ≅ B ↔ f(A) ≅ f(B)` for all `A, B ∈ C`. -/
def BorelReducibleClass (C : Set (RelationalConfiguration L₁ ℕ))
    (D : Set (RelationalConfiguration L₂ ℕ)) : Prop :=
  (isoSetoidOn C).BorelReducible (isoSetoidOn D)

end BorelReducibilityDefs

section BorelReducibilityBasic

variable {L₁ L₂ L₃ : Language.{0, 0}} [L₁.IsRelational] [L₂.IsRelational] [L₃.IsRelational]

theorem isoSetoidOn_iff {C : Set (RelationalConfiguration L₁ ℕ)} {c d : C} :
    isoSetoidOn C c d ↔ isoSetoid L₁ ℕ c.1 d.1 :=
  Iff.rfl

theorem BorelReducibleClass.toSetoid {C : Set (RelationalConfiguration L₁ ℕ)}
    {D : Set (RelationalConfiguration L₂ ℕ)} (h : BorelReducibleClass C D) :
    (isoSetoidOn C).BorelReducible (isoSetoidOn D) :=
  h

theorem BorelReducibleClass.of_ambient {C : Set (RelationalConfiguration L₁ ℕ)}
    {D : Set (RelationalConfiguration L₂ ℕ)}
    (f : RelationalConfiguration L₁ ℕ → RelationalConfiguration L₂ ℕ)
    (hf : Measurable f) (hmem : ∀ c ∈ C, f c ∈ D)
    (hiso : ∀ c ∈ C, ∀ d ∈ C, isoSetoid L₁ ℕ c d ↔ isoSetoid L₂ ℕ (f c) (f d)) :
    BorelReducibleClass C D :=
  Setoid.borelReducible_iff.mpr
    ⟨fun c => ⟨f c.1, hmem c.1 c.2⟩,
      (hf.comp measurable_subtype_coe).subtype_mk,
      fun c d => hiso c.1 c.2 d.1 d.2⟩

theorem BorelReducibleClass.refl (C : Set (RelationalConfiguration L₁ ℕ)) :
    BorelReducibleClass C C :=
  Setoid.BorelReducible.refl _

theorem BorelReducibleClass.trans {C : Set (RelationalConfiguration L₁ ℕ)}
    {D : Set (RelationalConfiguration L₂ ℕ)} {E : Set (RelationalConfiguration L₃ ℕ)}
    (h₁ : BorelReducibleClass C D) (h₂ : BorelReducibleClass D E) :
    BorelReducibleClass C E :=
  Setoid.BorelReducible.trans h₁ h₂

theorem BorelReducibleClass.of_subset {C D : Set (RelationalConfiguration L₁ ℕ)} (hCD : C ⊆ D) :
    BorelReducibleClass C D :=
  Setoid.borelReducible_iff.mpr ⟨Set.inclusion hCD, measurable_inclusion hCD, fun _ _ => Iff.rfl⟩

/-- **Definition 4.2 (`OnTopBorel`)**: A class `D` of countable `L`-structures is **on top for
Borel reducibility** if every Borel isomorphism-invariant class `C` of countable structures in any
countable relational vocabulary Borel reduces to `D`. -/
def OnTopBorel {L : Language.{0, 0}} [L.IsRelational]
    (D : Set (RelationalConfiguration L ℕ)) : Prop :=
  ∀ (L' : Language.{0, 0}) [L'.IsRelational] [∀ n, Countable (L'.Relations n)]
    (C : Set (RelationalConfiguration L' ℕ)),
    IsomorphismInvariant C → MeasurableSet C → BorelReducibleClass C D

theorem OnTopBorel.mk {L : Language.{0, 0}} [L.IsRelational]
    {D : Set (RelationalConfiguration L ℕ)}
    (h : ∀ (L' : Language.{0, 0}) [L'.IsRelational] [∀ n, Countable (L'.Relations n)]
      (C : Set (RelationalConfiguration L' ℕ)),
      IsomorphismInvariant C → MeasurableSet C → BorelReducibleClass C D) :
    OnTopBorel D :=
  h

theorem OnTopBorel.apply {L : Language.{0, 0}} [L.IsRelational]
    {D : Set (RelationalConfiguration L ℕ)} (hD : OnTopBorel D)
    (L' : Language.{0, 0}) [L'.IsRelational] [∀ n, Countable (L'.Relations n)]
    (C : Set (RelationalConfiguration L' ℕ))
    (hinv : IsomorphismInvariant C) (hmeas : MeasurableSet C) :
    BorelReducibleClass C D :=
  hD L' C hinv hmeas

theorem OnTopBorel.mono {L : Language.{0, 0}} [L.IsRelational]
    {C D : Set (RelationalConfiguration L ℕ)} (hC : OnTopBorel C) (hCD : C ⊆ D) :
    OnTopBorel D :=
  fun L' _ _ E hinv hmeas => (hC L' E hinv hmeas).trans (BorelReducibleClass.of_subset hCD)

theorem OnTopBorel.of_borelReducible {L₁ L₂ : Language.{0, 0}} [L₁.IsRelational] [L₂.IsRelational]
    {C : Set (RelationalConfiguration L₁ ℕ)} {D : Set (RelationalConfiguration L₂ ℕ)}
    (hC : OnTopBorel C) (hCD : BorelReducibleClass C D) : OnTopBorel D :=
  fun L' _ _ E hinv hmeas => (hC L' E hinv hmeas).trans hCD

end BorelReducibilityBasic

/-! ### 5. Automorphism groups of configurations -/

section AutConfig

variable {L : Language.{0, 0}}

/-- The automorphism group of a relational configuration `c` on `ℕ`: permutations fixing `c` under
the logic action. -/
def AutConfig (c : RelationalConfiguration L ℕ) : Subgroup (Equiv.Perm ℕ) where
  carrier := {f : Equiv.Perm ℕ | f • c = c}
  mul_mem' := fun {f g} hf hg => by
    change (f * g) • c = c
    rw [mul_smul, hg, hf]
  one_mem' := one_smul _ _
  inv_mem' := fun {f} hf => by
    change f⁻¹ • c = c
    rw [← hf, inv_smul_smul, hf]

@[simp]
theorem mem_autConfig_iff {c : RelationalConfiguration L ℕ} {f : Equiv.Perm ℕ} :
    f ∈ AutConfig c ↔ f • c = c :=
  Iff.rfl

/-- For a simple-graph configuration `c`, `AutConfig c` is canonically isomorphic as a group to
the graph automorphism group `(c.toSimpleGraph hc) ≃g (c.toSimpleGraph hc)`. -/
def autConfigGraphEquiv (c : RelationalConfiguration Language.graph ℕ) (hc : IsSimpleGraph c) :
    AutConfig c ≃* ((c.toSimpleGraph hc) ≃g (c.toSimpleGraph hc)) where
  toFun f :=
    { toEquiv := f.1
      map_rel_iff' := fun {u v} => by
        rw [toSimpleGraph_adj, toSimpleGraph_adj]
        have hf : f.1 • c = c := f.2
        have hev := congrArg (fun d : RelationalConfiguration Language.graph ℕ =>
          d.eval (adjAtom (f.1 u) (f.1 v))) hf
        rw [eval_perm_smul, adjAtom_map, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hev
        exact (Bool.eq_iff_iff.mp hev).symm }
  invFun g :=
    ⟨g.toEquiv, by
      ext a
      induction a using Atom.induction_adjAtom with
      | h u v =>
        rw [eval_perm_smul, adjAtom_map, Bool.eq_iff_iff]
        have hrel := g.map_rel_iff (a := g.symm u) (b := g.symm v)
        simp only [toSimpleGraph_adj, RelIso.apply_symm_apply] at hrel
        exact hrel.symm⟩
  left_inv f := Subtype.ext (Equiv.ext fun _ => rfl)
  right_inv g := RelIso.ext fun _ => rfl
  map_mul' f g := RelIso.ext fun _ => rfl

end AutConfig

end Papers.arxiv_2512_09832

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Caviglia, Amartya Goswami, Luca
   Mesiti, "$\mu$-elements: An extension of essential elements", arXiv:2503.06739 (v1),
   https://arxiv.org/abs/2503.06739v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.CompactlyGenerated.Basic
public import Papers.arxiv_2503_06739.Defs

import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Find

/-!
# Non-Modular Counterexamples for Compactly Generated Socle Bounds

This module formalizes the non-modular compactly generated counterexamples showing that modularity
is essential in Section 3, Proposition 3.19 (`\label{muel}`, lines 398--413) of Caviglia, Goswami,
and Mesiti, *$\mu$-elements: An extension of essential elements* (`arXiv:2503.06739v1`), as well as
in Călugăreanu's `[Cal00, Thm 5.1]` and `[Cal00, Thm 6.7]`:

- `Papers.arxiv_2503_06739.not_sInf_ne_bot_isMuElement_le_socle_of_nonmodular_quantale`:
  constructs the nontrivial, atomless, compactly generated, non-modular integral commutative
  quantale `AdjoinTopQuantale (RevPrefix × RevPrefix)` where `socle = ⊥` while the least essential
  (and least nonzero $\mu$-) element is `AdjoinTopQuantale.of ⊤`, refuting `[Cal00, Thm 5.1]` and
  the nonzero form of Proposition 3.19(1).
- `Papers.arxiv_2503_06739.not_socle_eq_top_of_forall_ne_bot_isProper_not_isMuElement_nonmodular`:
  shows that `RevPrefix × RevPrefix` is a nontrivial compactly generated non-modular lattice with no
  nonzero proper $\mu$-elements yet `socle = ⊥ ≠ ⊤`.
- `Papers.arxiv_2503_06739.not_socle_eq_top_of_complemented_compactlyGenerated_nonmodular`:
  constructs the complemented compactly generated non-modular lattice `InftyComplemented` where
  `socle = m ≠ ⊤`, refuting `[Cal00, Thm 6.7]` (invoked in the proof of Proposition 3.19(2)).

See `README.md#formalization-notes` §5.
-/

public section

namespace Papers.arxiv_2503_06739

/-! ### Prefix Helper Lemmas and Reverse-Prefix Binary Tree Lattice `RevPrefix` -/

private lemma prefix_or_prefix_of_prefix_right :
    ∀ {u v w : List Bool}, u <+: w → v <+: w → u <+: v ∨ v <+: u
  | [], _, _, _, _ => Or.inl List.nil_prefix
  | _ :: _, [], _, _, _ => Or.inr List.nil_prefix
  | a :: us, b :: vs, [], hu, _ => absurd hu (by simp)
  | a :: us, b :: vs, c :: ws, hu, hv => by
    obtain ⟨rfl, hu'⟩ := List.cons_prefix_cons.mp hu
    obtain ⟨rfl, hv'⟩ := List.cons_prefix_cons.mp hv
    rcases prefix_or_prefix_of_prefix_right hu' hv' with h | h
    · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
    · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, h⟩)

private lemma prefix_of_prefix_length_le :
    ∀ {p q xs : List Bool}, p <+: xs → q <+: xs → q.length ≤ p.length → q <+: p
  | _, [], _, _, _, _ => List.nil_prefix
  | [], _ :: _, _, _, _, hlen => absurd hlen (by simp)
  | a :: ps, b :: qs, [], hp, _, _ => absurd hp (by simp)
  | a :: ps, b :: qs, c :: xs, hp, hq, hlen => by
    obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.mp hp
    obtain ⟨rfl, hq'⟩ := List.cons_prefix_cons.mp hq
    exact List.cons_prefix_cons.mpr
      ⟨rfl, prefix_of_prefix_length_le hp' hq' (Nat.le_of_succ_le_succ hlen)⟩

/-- Reverse-prefix binary tree with adjoined bottom: `node u ≤ node v ↔ v <+: u`. -/
private inductive RevPrefix : Type
  | bot : RevPrefix
  | node : List Bool → RevPrefix
  deriving DecidableEq

namespace RevPrefix

private def le : RevPrefix → RevPrefix → Prop
  | bot, _ => True
  | node _, bot => False
  | node u, node v => v <+: u

private instance instLE : LE RevPrefix := ⟨le⟩

private lemma le_def (x y : RevPrefix) : (x ≤ y) = le x y := rfl

@[simp]
private lemma le_node_iff {u v : List Bool} : node u ≤ node v ↔ v <+: u := Iff.rfl

@[simp]
private lemma not_node_le_bot (u : List Bool) : ¬ node u ≤ bot := by
  simp [le_def, le]

private instance instPartialOrder : PartialOrder RevPrefix where
  le := (· ≤ ·)
  le_refl x := by cases x <;> simp [le_def, le]
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp only [le_def, le] at hxy hyz ⊢
    · exact List.IsPrefix.trans hyz hxy
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> simp only [le_def, le] at hxy hyx ⊢
    · exact congrArg node
        (List.IsPrefix.eq_of_length hyx (Nat.le_antisymm hyx.length_le hxy.length_le))

private def commonPrefix : List Bool → List Bool → List Bool
  | a :: xs, b :: ys => if a = b then a :: commonPrefix xs ys else []
  | _, _ => []

private lemma commonPrefix_isPrefix_left : ∀ xs ys, commonPrefix xs ys <+: xs
  | [], _ => List.nil_prefix
  | _ :: _, [] => List.nil_prefix
  | a :: xs, b :: ys => by
    dsimp [commonPrefix]; split_ifs with h
    · subst h; exact List.cons_prefix_cons.mpr ⟨rfl, commonPrefix_isPrefix_left xs ys⟩
    · exact List.nil_prefix

private lemma commonPrefix_isPrefix_right : ∀ xs ys, commonPrefix xs ys <+: ys
  | [], _ => List.nil_prefix
  | _ :: _, [] => List.nil_prefix
  | a :: xs, b :: ys => by
    dsimp [commonPrefix]; split_ifs with h
    · subst h; exact List.cons_prefix_cons.mpr ⟨rfl, commonPrefix_isPrefix_right xs ys⟩
    · exact List.nil_prefix

private lemma isPrefix_commonPrefix :
    ∀ {p xs ys}, p <+: xs → p <+: ys → p <+: commonPrefix xs ys
  | [], _, _, _, _ => List.nil_prefix
  | _ :: _, [], _, hx, _ => absurd hx (by simp)
  | _ :: _, _, [], _, hy => absurd hy (by simp)
  | c :: ps, a :: xs, b :: ys, hx, hy => by
    obtain ⟨rfl, hpx⟩ := List.cons_prefix_cons.mp hx
    obtain ⟨rfl, hpy⟩ := List.cons_prefix_cons.mp hy
    simpa [commonPrefix] using isPrefix_commonPrefix hpx hpy

private noncomputable def lcpOfList (xs : List Bool) (P : List Bool → Prop) : List Bool :=
  @List.foldl (List Bool) (List Bool)
    (fun acc p ↦ @ite _ (P p ∧ acc.length ≤ p.length)
      (@instDecidableAnd _ _ (Classical.propDecidable _) (Nat.decLe _ _)) p acc)
    [] (List.inits xs)

private lemma lcpOfList_spec (xs : List Bool) (P : List Bool → Prop) (h0 : P []) :
    lcpOfList xs P <+: xs ∧ P (lcpOfList xs P) ∧ ∀ q, q <+: xs → P q → q <+: lcpOfList xs P := by
  let step : List Bool → List Bool → List Bool := fun acc p ↦
    @ite _ (P p ∧ acc.length ≤ p.length)
      (@instDecidableAnd _ _ (Classical.propDecidable _) (Nat.decLe _ _)) p acc
  have hfold : ∀ (L : List (List Bool)) (acc : List Bool),
      acc <+: xs → P acc → (∀ p ∈ L, p <+: xs) →
      let res := L.foldl step acc
      res <+: xs ∧ P res ∧ acc.length ≤ res.length ∧
        ∀ p ∈ L, P p → p.length ≤ res.length := by
    intro L
    induction L with
    | nil =>
      intro acc ha hPa _
      exact ⟨ha, hPa, le_rfl, fun _ hm ↦ absurd hm List.not_mem_nil⟩
    | cons p ps ih =>
      intro acc ha hPa hsub
      dsimp only [List.foldl_cons]
      have hp_xs : p <+: xs := hsub p List.mem_cons_self
      have hps_xs : ∀ q ∈ ps, q <+: xs := fun q hq ↦ hsub q (List.mem_cons_of_mem p hq)
      by_cases hcond : P p ∧ acc.length ≤ p.length
      · have hite : step acc p = p := by
          dsimp only [step]; simp [hcond]
        rw [hite]
        obtain ⟨h1, h2, h3, h4⟩ := ih p hp_xs hcond.1 hps_xs
        refine ⟨h1, h2, hcond.2.trans h3, fun q hq hPq ↦ ?_⟩
        rcases List.mem_cons.mp hq with rfl | hqps
        · exact h3
        · exact h4 q hqps hPq
      · have hite : step acc p = acc := by
          dsimp only [step]; simp [hcond]
        rw [hite]
        obtain ⟨h1, h2, h3, h4⟩ := ih acc ha hPa hps_xs
        refine ⟨h1, h2, h3, fun q hq hPq ↦ ?_⟩
        rcases List.mem_cons.mp hq with rfl | hqps
        · have hlt : q.length < acc.length := by
            by_contra hle; exact hcond ⟨hPq, Nat.le_of_not_lt hle⟩
          exact (Nat.le_of_lt hlt).trans h3
        · exact h4 q hqps hPq
  obtain ⟨hres_xs, hres_P, _, hres_max⟩ :=
    hfold (List.inits xs) [] List.nil_prefix h0 fun p hp ↦ (List.mem_inits p xs).mp hp
  refine ⟨hres_xs, hres_P, fun q hqx hPq ↦ ?_⟩
  exact prefix_of_prefix_length_le hres_xs hqx (hres_max q ((List.mem_inits q xs).mpr hqx) hPq)

private noncomputable def sSupFun (s : Set RevPrefix) : RevPrefix :=
  let _ := Classical.propDecidable
  if h : ∃ u, node u ∈ s then
    node (lcpOfList h.choose (fun p ↦ ∀ w, node w ∈ s → p <+: w))
  else
    bot

private lemma isLUB_sSupFun (s : Set RevPrefix) : IsLUB s (sSupFun s) := by
  classical
  dsimp only [sSupFun]
  split_ifs with h
  · set xs := h.choose
    set P : List Bool → Prop := fun p ↦ ∀ w, node w ∈ s → p <+: w
    have hxs : node xs ∈ s := h.choose_spec
    have h0 : P [] := fun _ _ ↦ List.nil_prefix
    obtain ⟨_, hPl, hmax⟩ := lcpOfList_spec xs P h0
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · cases x with
      | bot => trivial
      | node w => exact le_node_iff.mpr (hPl w hx)
    · cases y with
      | bot => exact absurd (hy hxs) (not_node_le_bot xs)
      | node p =>
        exact le_node_iff.mpr (hmax p (le_node_iff.mp (hy hxs)) fun w hw ↦ le_node_iff.mp (hy hw))
  · refine ⟨fun x hx ↦ ?_, fun _ _ ↦ trivial⟩
    cases x with
    | bot => trivial
    | node u => exact absurd ⟨u, hx⟩ h

private noncomputable instance instSupSet : SupSet RevPrefix := ⟨sSupFun⟩

private noncomputable instance instCompleteLattice : CompleteLattice RevPrefix :=
  completeLatticeOfSup RevPrefix isLUB_sSupFun

@[simp]
private lemma bot_eq : (⊥ : RevPrefix) = bot := by
  cases h : (⊥ : RevPrefix) with
  | bot => rfl
  | node w =>
    exfalso
    have hle : (⊥ : RevPrefix) ≤ bot := bot_le
    rw [h] at hle
    exact not_node_le_bot w hle

@[simp]
private lemma top_eq : (⊤ : RevPrefix) = node [] :=
  le_antisymm (by
    cases h : (⊤ : RevPrefix) with
    | bot => exact absurd (h ▸ (le_top : node [] ≤ ⊤)) (not_node_le_bot [])
    | node w => exact le_node_iff.mpr List.nil_prefix) le_top

private lemma length_lt_of_node_lt {u v : List Bool} (h : node u < node v) :
    v.length < u.length := by
  rcases lt_iff_le_and_ne.mp h with ⟨hvu, hne⟩
  refine lt_of_le_of_ne (le_node_iff.mp hvu).length_le fun heq ↦ hne ?_
  exact congrArg node (List.IsPrefix.eq_of_length (le_node_iff.mp hvu) heq).symm

private lemma length_le_of_node_le {u v : List Bool} (h : node u ≤ node v) :
    v.length ≤ u.length :=
  (le_node_iff.mp h).length_le

private lemma acc_gt_node (u : List Bool) : Acc (fun x y : RevPrefix ↦ y < x) (node u) := by
  induction hn : u.length using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    refine ⟨node u, fun b hb ↦ ?_⟩
    cases b with
    | bot =>
      exfalso
      exact not_node_le_bot u (bot_eq ▸ hb.le)
    | node v =>
      exact ih v.length (hn ▸ length_lt_of_node_lt hb) v rfl

private lemma wellFoundedGT : WellFoundedGT RevPrefix := by
  refine ⟨fun a ↦ ?_⟩
  cases a with
  | node u => exact acc_gt_node u
  | bot =>
    refine ⟨bot, fun b hb ↦ ?_⟩
    cases b with
    | bot => exact absurd hb (lt_irrefl _)
    | node v => exact acc_gt_node v

private lemma acc_gt_prod_node_node (u v : List Bool) :
    Acc (fun x y : RevPrefix × RevPrefix ↦ y < x) (node u, node v) := by
  induction hn : u.length + v.length using Nat.strong_induction_on generalizing u v with
  | ind n ih =>
    refine ⟨(node u, node v), fun p hp ↦ ?_⟩
    rcases p with ⟨a, b⟩
    cases a with
    | bot =>
      exfalso
      have h1 : node u ≤ bot := bot_eq ▸ hp.le.1
      exact not_node_le_bot u h1
    | node u' =>
      cases b with
      | bot =>
        exfalso
        have h2 : node v ≤ bot := bot_eq ▸ hp.le.2
        exact not_node_le_bot v h2
      | node v' =>
        have hlt : u'.length + v'.length < n := by
          rw [← hn]
          rcases Prod.lt_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Nat.add_lt_add_of_lt_of_le (length_lt_of_node_lt h1) (length_le_of_node_le h2)
          · exact Nat.add_lt_add_of_le_of_lt (length_le_of_node_le h1) (length_lt_of_node_lt h2)
        exact ih (u'.length + v'.length) hlt u' v' rfl

private lemma acc_gt_prod_bot_node (v : List Bool) :
    Acc (fun x y : RevPrefix × RevPrefix ↦ y < x) (bot, node v) := by
  induction hn : v.length using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    refine ⟨(bot, node v), fun p hp ↦ ?_⟩
    rcases p with ⟨a, b⟩
    cases b with
    | bot =>
      exfalso
      have h2 : node v ≤ bot := bot_eq ▸ hp.le.2
      exact not_node_le_bot v h2
    | node v' =>
      cases a with
      | node u' => exact acc_gt_prod_node_node u' v'
      | bot =>
        have hlt : node v < node v' := by
          rcases Prod.lt_iff.mp hp with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd h1 (lt_irrefl _)
          · exact h2
        exact ih v'.length (hn ▸ length_lt_of_node_lt hlt) v' rfl

private lemma acc_gt_prod_node_bot (u : List Bool) :
    Acc (fun x y : RevPrefix × RevPrefix ↦ y < x) (node u, bot) := by
  induction hn : u.length using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    refine ⟨(node u, bot), fun p hp ↦ ?_⟩
    rcases p with ⟨a, b⟩
    cases a with
    | bot =>
      exfalso
      have h1 : node u ≤ bot := bot_eq ▸ hp.le.1
      exact not_node_le_bot u h1
    | node u' =>
      cases b with
      | node v' => exact acc_gt_prod_node_node u' v'
      | bot =>
        have hlt : node u < node u' := by
          rcases Prod.lt_iff.mp hp with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact h1
          · exact absurd h2 (lt_irrefl _)
        exact ih u'.length (hn ▸ length_lt_of_node_lt hlt) u' rfl

private lemma wellFoundedGT_prod : WellFoundedGT (RevPrefix × RevPrefix) := by
  refine ⟨fun ⟨a, b⟩ ↦ ?_⟩
  cases a with
  | node u =>
    cases b with
    | node v => exact acc_gt_prod_node_node u v
    | bot => exact acc_gt_prod_node_bot u
  | bot =>
    cases b with
    | node v => exact acc_gt_prod_bot_node v
    | bot =>
      refine ⟨(bot, bot), fun ⟨a', b'⟩ hp ↦ ?_⟩
      cases a' with
      | node u' =>
        cases b' with
        | node v' => exact acc_gt_prod_node_node u' v'
        | bot => exact acc_gt_prod_node_bot u'
      | bot =>
        cases b' with
        | node v' => exact acc_gt_prod_bot_node v'
        | bot => exact absurd hp (lt_irrefl _)

private lemma sup_eq_node_commonPrefix (u v : List Bool) :
    node u ⊔ node v = node (commonPrefix u v) := by
  refine le_antisymm ?_ ?_
  · exact sup_le (le_node_iff.mpr (commonPrefix_isPrefix_left u v))
      (le_node_iff.mpr (commonPrefix_isPrefix_right u v))
  · cases hsup : node u ⊔ node v with
    | bot =>
      have h1 : node u ≤ bot := hsup ▸ le_sup_left
      exact absurd h1 (not_node_le_bot u)
    | node p =>
      exact le_node_iff.mpr (isPrefix_commonPrefix
        (le_node_iff.mp (hsup ▸ (le_sup_left : node u ≤ node u ⊔ node v)))
        (le_node_iff.mp (hsup ▸ (le_sup_right : node v ≤ node u ⊔ node v))))

private lemma inf_eq_of_not_prefix {u v : List Bool} (huv : ¬ u <+: v) (hvu : ¬ v <+: u) :
    node u ⊓ node v = ⊥ := by
  cases hinf : node u ⊓ node v with
  | bot => exact bot_eq.symm
  | node w =>
    have h1 : u <+: w := le_node_iff.mp (hinf ▸ (inf_le_left : node u ⊓ node v ≤ node u))
    have h2 : v <+: w := le_node_iff.mp (hinf ▸ (inf_le_right : node u ⊓ node v ≤ node v))
    rcases prefix_or_prefix_of_prefix_right h1 h2 with h | h
    · exact absurd h huv
    · exact absurd h hvu

private lemma exists_disjoint_of_ne_top {a : RevPrefix} (ha1 : a ≠ ⊤) :
    ∃ d : RevPrefix, d ≠ ⊥ ∧ a ⊓ d = ⊥ := by
  cases a with
  | bot => exact ⟨⊤, by simp [top_eq, bot_eq], by rw [← bot_eq, bot_inf_eq]⟩
  | node u =>
    cases u with
    | nil => exact absurd top_eq.symm ha1
    | cons c cs =>
      refine ⟨node [!c], by simp [bot_eq], inf_eq_of_not_prefix ?_ ?_⟩
      · intro h
        have hhd := (List.cons_prefix_cons.mp h).1
        cases c <;> simp at hhd
      · intro h
        have hhd := (List.cons_prefix_cons.mp h).1
        cases c <;> simp at hhd

private lemma two_below_of_ne_bot {b : RevPrefix} (hb0 : b ≠ ⊥) :
    ∃ b₁ b₂ : RevPrefix, b₁ ≠ ⊥ ∧ b₂ ≠ ⊥ ∧ b₁ ≤ b ∧ b₂ ≤ b ∧ b₁ ⊓ b₂ = ⊥ := by
  cases b with
  | bot => exact absurd bot_eq.symm hb0
  | node v =>
    refine ⟨node (v ++ [false]), node (v ++ [true]), by simp [bot_eq], by simp [bot_eq],
      le_node_iff.mpr (List.prefix_append v [false]),
      le_node_iff.mpr (List.prefix_append v [true]), inf_eq_of_not_prefix ?_ ?_⟩
    · intro h
      have h1 := List.IsPrefix.eq_of_length h (by simp)
      have h2 := congrArg List.getLast? h1
      simp at h2
    · intro h
      have h1 := List.IsPrefix.eq_of_length h (by simp)
      have h2 := congrArg List.getLast? h1
      simp at h2

private lemma prod_not_isMuElement_fst_ne_top_snd_ne_bot {a b : RevPrefix}
    (ha1 : a ≠ ⊤) (hb0 : b ≠ ⊥) : ¬ IsMuElement ((a, b) : RevPrefix × RevPrefix) := by
  intro hmu
  obtain ⟨d, hd0, had⟩ := exists_disjoint_of_ne_top ha1
  obtain ⟨b₁, b₂, hb₁0, hb₂0, hb₁, hb₂, hb₁₂⟩ := two_below_of_ne_bot hb0
  let y : RevPrefix × RevPrefix := (d, b₁)
  let z : RevPrefix × RevPrefix := (d, b₂)
  have hyz : y ⊓ z ≠ ⊥ := fun hbot ↦ by
    have h1 : d ⊓ d = ⊥ := congrArg Prod.fst hbot
    rw [inf_idem] at h1; exact hd0 h1
  have hpy : (a, b) ⊓ y ≠ ⊥ := fun hbot ↦ by
    have h2 : b ⊓ b₁ = ⊥ := congrArg Prod.snd hbot
    rw [inf_eq_right.mpr hb₁] at h2; exact hb₁0 h2
  have hpz : (a, b) ⊓ z ≠ ⊥ := fun hbot ↦ by
    have h2 : b ⊓ b₂ = ⊥ := congrArg Prod.snd hbot
    rw [inf_eq_right.mpr hb₂] at h2; exact hb₂0 h2
  apply isMuElement_iff_forall_two.mp hmu y z hyz hpy hpz
  apply Prod.ext
  · change a ⊓ (d ⊓ d) = ⊥; rw [inf_idem, had]
  · change b ⊓ (b₁ ⊓ b₂) = ⊥; rw [hb₁₂, inf_bot_eq]

private lemma prod_not_isMuElement_snd_ne_top_fst_ne_bot {a b : RevPrefix}
    (ha0 : a ≠ ⊥) (hb1 : b ≠ ⊤) : ¬ IsMuElement ((a, b) : RevPrefix × RevPrefix) := by
  intro hmu
  obtain ⟨d, hd0, hbd⟩ := exists_disjoint_of_ne_top hb1
  obtain ⟨a₁, a₂, ha₁0, ha₂0, ha₁, ha₂, ha₁₂⟩ := two_below_of_ne_bot ha0
  let y : RevPrefix × RevPrefix := (a₁, d)
  let z : RevPrefix × RevPrefix := (a₂, d)
  have hyz : y ⊓ z ≠ ⊥ := fun hbot ↦ by
    have h2 : d ⊓ d = ⊥ := congrArg Prod.snd hbot
    rw [inf_idem] at h2; exact hd0 h2
  have hpy : (a, b) ⊓ y ≠ ⊥ := fun hbot ↦ by
    have h1 : a ⊓ a₁ = ⊥ := congrArg Prod.fst hbot
    rw [inf_eq_right.mpr ha₁] at h1; exact ha₁0 h1
  have hpz : (a, b) ⊓ z ≠ ⊥ := fun hbot ↦ by
    have h1 : a ⊓ a₂ = ⊥ := congrArg Prod.fst hbot
    rw [inf_eq_right.mpr ha₂] at h1; exact ha₂0 h1
  apply isMuElement_iff_forall_two.mp hmu y z hyz hpy hpz
  apply Prod.ext
  · change a ⊓ (a₁ ⊓ a₂) = ⊥; rw [ha₁₂, inf_bot_eq]
  · change b ⊓ (d ⊓ d) = ⊥; rw [inf_idem, hbd]

private lemma not_isMuElement_prod_of_ne_bot_ne_top {p : RevPrefix × RevPrefix}
    (hp0 : p ≠ ⊥) (hp1 : p ≠ ⊤) : ¬ IsMuElement p := by
  rcases p with ⟨a, b⟩
  by_cases ha1 : a = ⊤
  · subst ha1
    have hb1 : b ≠ ⊤ := fun h ↦ hp1 (Prod.ext rfl h)
    exact prod_not_isMuElement_snd_ne_top_fst_ne_bot (by simp [top_eq, bot_eq]) hb1
  · by_cases hb0 : b = ⊥
    · subst hb0
      have ha0 : a ≠ ⊥ := fun h ↦ hp0 (Prod.ext h rfl)
      exact prod_not_isMuElement_snd_ne_top_fst_ne_bot ha0 (by simp [top_eq, bot_eq])
    · exact prod_not_isMuElement_fst_ne_top_snd_ne_bot ha1 hb0

private lemma not_isModularLattice_prod : ¬ IsModularLattice (RevPrefix × RevPrefix) := by
  intro hmod
  let x : RevPrefix × RevPrefix := (node [false, false], ⊥)
  let y : RevPrefix × RevPrefix := (node [true], ⊥)
  let z : RevPrefix × RevPrefix := (node [false], ⊥)
  have hxz : x ≤ z := ⟨le_node_iff.mpr ⟨[false], rfl⟩, bot_le⟩
  have hineq := sup_inf_le_assoc_of_le y hxz
  have hyz : y ⊓ z = ⊥ :=
    Prod.ext (inf_eq_of_not_prefix (by decide) (by decide)) (inf_idem (⊥ : RevPrefix))
  have hxy : x ⊔ y = (⊤, ⊥) := Prod.ext
    (by change node [false, false] ⊔ node [true] = ⊤
        rw [sup_eq_node_commonPrefix]; simp [commonPrefix, top_eq])
    (sup_idem (⊥ : RevPrefix))
  rw [hxy, hyz, sup_bot_eq] at hineq
  have h1 : ((⊤, (⊥ : RevPrefix)) ⊓ z).1 ≤ x.1 := hineq.1
  change (⊤ ⊓ node [false]) ≤ node [false, false] at h1
  rw [top_inf_eq] at h1
  have hbad : [false, false] <+: [false] := le_node_iff.mp h1
  have hlen' := hbad.length_le
  simp at hlen'

private lemma not_isAtom_prod (p : RevPrefix × RevPrefix) : ¬ IsAtom p := by
  intro hp
  rcases p with ⟨a, b⟩
  by_cases ha : a = ⊥
  · subst ha
    have hb : b ≠ ⊥ := fun h ↦ hp.1 (Prod.ext rfl h)
    cases b with
    | bot => exact hb bot_eq.symm
    | node v =>
      have hlt_b : node (v ++ [false]) < node v := lt_of_le_of_ne
        (le_node_iff.mpr (List.prefix_append v [false])) fun h ↦ by
          have hl := congrArg (fun x : RevPrefix ↦ match x with | bot => 0 | node l => l.length) h
          simp at hl
      have hlt : ((⊥ : RevPrefix), node (v ++ [false])) < (⊥, node v) :=
        Prod.lt_of_le_of_lt le_rfl hlt_b
      have hbot := (hp.le_iff.mp hlt.le).resolve_right hlt.ne
      have h2 : node (v ++ [false]) = ⊥ := congrArg Prod.snd hbot
      rw [bot_eq] at h2; exact noConfusion h2
  · have hlt : ((⊥ : RevPrefix), b) < (a, b) :=
      Prod.lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr ha) le_rfl
    have hbot := (hp.le_iff.mp hlt.le).resolve_right hlt.ne
    by_cases hb : b = ⊥
    · subst hb
      cases a with
      | bot => exact ha bot_eq.symm
      | node u =>
        have hlt_a : node (u ++ [false]) < node u := lt_of_le_of_ne
          (le_node_iff.mpr (List.prefix_append u [false])) fun h ↦ by
            have hl := congrArg (fun x : RevPrefix ↦
              match x with | bot => 0 | node l => l.length) h
            simp at hl
        have hlt' : (node (u ++ [false]), (⊥ : RevPrefix)) < (node u, ⊥) :=
          Prod.lt_of_lt_of_le hlt_a le_rfl
        have hbot' := (hp.le_iff.mp hlt'.le).resolve_right hlt'.ne
        have h1 : node (u ++ [false]) = ⊥ := congrArg Prod.fst hbot'
        rw [bot_eq] at h1; exact noConfusion h1
    · exact hb (congrArg Prod.snd hbot)

end RevPrefix

/-! ### `AdjoinTopQuantale` Helper Lemmas and Non-Modular Quantale Counterexample -/

private lemma withTop_wellFoundedGT {L : Type*} [Preorder L] [WellFoundedGT L] :
    WellFoundedGT (WithTop L) := by
  refine ⟨fun a ↦ ?_⟩
  cases a with
  | top => exact ⟨⊤, fun b hb ↦ absurd hb (not_lt_of_ge le_top)⟩
  | coe x =>
    have hx : Acc (fun u v : L ↦ v < u) x := wellFounded_gt.apply x
    induction hx with
    | intro x _ ih =>
      refine ⟨(x : WithTop L), fun b hb ↦ ?_⟩
      cases b with
      | top => exact ⟨⊤, fun c hc ↦ absurd hc (not_lt_of_ge le_top)⟩
      | coe y => exact ih y (WithTop.coe_lt_coe.mp hb)

private lemma adjoinTop_wellFoundedGT {L : Type*} [CompleteLattice L] [WellFoundedGT L] :
    WellFoundedGT (AdjoinTopQuantale L) := by
  let _ : WellFoundedGT (WithTop L) := withTop_wellFoundedGT
  let e : AdjoinTopQuantale L ≃o WithTop L := AdjoinTopQuantale.orderIso L
  exact (InvImage.wf e (wellFounded_gt : WellFounded (fun a b : WithTop L ↦ b < a))).mono
    fun a b hab ↦ e.strictMono hab

private lemma adjoinTop_not_isModularLattice {L : Type*} [CompleteLattice L]
    (h : ¬ IsModularLattice L) : ¬ IsModularLattice (AdjoinTopQuantale L) := by
  intro hmod; apply h
  refine ⟨fun {x} y {z} hxz ↦ ?_⟩
  have h1 : (AdjoinTopQuantale.of x ⊔ AdjoinTopQuantale.of y) ⊓ AdjoinTopQuantale.of z ≤
      AdjoinTopQuantale.of x ⊔ AdjoinTopQuantale.of y ⊓ AdjoinTopQuantale.of z :=
    sup_inf_le_assoc_of_le (AdjoinTopQuantale.of y) (AdjoinTopQuantale.of_le_of.mpr hxz)
  simpa [← AdjoinTopQuantale.of_sup, ← AdjoinTopQuantale.of_inf] using h1

private lemma adjoinTop_not_isAtom {L : Type*} [CompleteLattice L] [Nontrivial L]
    (hno : ∀ a : L, ¬ IsAtom a) (x : AdjoinTopQuantale L) : ¬ IsAtom x := by
  intro hx
  rcases AdjoinTopQuantale.eq_top_or_exists_of x with rfl | ⟨a, rfl⟩
  · have hlt_top : AdjoinTopQuantale.of (⊤ : L) < ⊤ :=
      lt_of_le_of_ne le_top (AdjoinTopQuantale.of_ne_top ⊤)
    rcases hx.le_iff.mp hlt_top.le with h0 | h1
    · rw [AdjoinTopQuantale.of_eq_bot_iff] at h0; exact top_ne_bot h0
    · exact hlt_top.ne h1
  · apply hno a
    refine ⟨by simpa using hx.1, fun b hba ↦ ?_⟩
    rcases hx.le_iff.mp (lt_of_le_of_ne (AdjoinTopQuantale.of_le_of.mpr hba.le)
      (fun heq ↦ hba.ne (AdjoinTopQuantale.of_inj.mp heq))).le with h0 | h1
    · exact AdjoinTopQuantale.of_eq_bot_iff.mp h0
    · exact absurd (AdjoinTopQuantale.of_inj.mp h1) hba.ne

private lemma adjoinTop_not_isMuElement_of_ne {L : Type*} [CompleteLattice L]
    (hnot : ∀ a : L, a ≠ ⊥ → a ≠ ⊤ → ¬ IsMuElement a)
    {x : AdjoinTopQuantale L} (hx0 : x ≠ ⊥) (hx_top : x ≠ AdjoinTopQuantale.of ⊤) (hx1 : x ≠ ⊤) :
    ¬ IsMuElement x := by
  rcases AdjoinTopQuantale.eq_top_or_exists_of x with rfl | ⟨a, rfl⟩
  · exact absurd rfl hx1
  · have ha0 : a ≠ ⊥ := fun h ↦ hx0 (by simp [h])
    have ha1 : a ≠ ⊤ := fun h ↦ hx_top (by simp [h])
    intro hmu
    apply hnot a ha0 ha1
    rw [isMuElement_iff_forall_two] at hmu ⊢
    intro y z hyz hay haz hbot
    have hyz' : AdjoinTopQuantale.of y ⊓ AdjoinTopQuantale.of z ≠ ⊥ := by
      rw [← AdjoinTopQuantale.of_inf, ne_eq, AdjoinTopQuantale.of_eq_bot_iff]; exact hyz
    have hay' : AdjoinTopQuantale.of a ⊓ AdjoinTopQuantale.of y ≠ ⊥ := by
      rw [← AdjoinTopQuantale.of_inf, ne_eq, AdjoinTopQuantale.of_eq_bot_iff]; exact hay
    have haz' : AdjoinTopQuantale.of a ⊓ AdjoinTopQuantale.of z ≠ ⊥ := by
      rw [← AdjoinTopQuantale.of_inf, ne_eq, AdjoinTopQuantale.of_eq_bot_iff]; exact haz
    apply hmu (AdjoinTopQuantale.of y) (AdjoinTopQuantale.of z) hyz' hay' haz'
    rw [← AdjoinTopQuantale.of_inf, ← AdjoinTopQuantale.of_inf, AdjoinTopQuantale.of_eq_bot_iff]
    exact hbot

private lemma adjoinTop_isEssentialElement_of_top {L : Type*} [CompleteLattice L] [Nontrivial L] :
    IsEssentialElement (AdjoinTopQuantale.of (⊤ : L)) := by
  rw [isEssentialElement_iff]
  intro y hy0
  rcases AdjoinTopQuantale.eq_top_or_exists_of y with rfl | ⟨b, rfl⟩
  · rw [inf_top_eq, ← AdjoinTopQuantale.of_bot, ne_eq, AdjoinTopQuantale.of_inj]
    exact top_ne_bot
  · have hinf : AdjoinTopQuantale.of (⊤ : L) ⊓ AdjoinTopQuantale.of b = AdjoinTopQuantale.of b := by
      rw [← AdjoinTopQuantale.of_inf, top_inf_eq]
    rw [hinf]
    exact hy0

/-- Non-modular compactly generated integral commutative quantale
`M = AdjoinTopQuantale (RevPrefix × RevPrefix)` refuting `[Cal00, Thm 5.1]` and Proposition 3.19(1)
(in nonzero form) without modularity: `M` is nontrivial, atomless (`socle M = ⊥`), has `of ⊤` as
least essential (and least nonzero $\mu$-) element, hence
`sInf {x | IsEssentialElement x} = of ⊤ ≠ ⊥ = socle M` and
`¬ sInf {x | x ≠ ⊥ ∧ IsMuElement x} ≤ socle M`. -/
theorem not_sInf_ne_bot_isMuElement_le_socle_of_nonmodular_quantale :
    ∃ (M : Type) (_ : CommMonoid M) (_ : CompleteLattice M) (_ : IsQuantale M)
      (_ : MultiplicativeLattice.IsIntegral M) (_ : IsCompactlyGenerated M) (_ : Nontrivial M),
      ¬ IsModularLattice M ∧ socle M = ⊥ ∧
        sInf {x : M | IsEssentialElement x} ≠ socle M ∧
        ¬ sInf {x : M | x ≠ ⊥ ∧ IsMuElement x} ≤ socle M := by
  let _ : WellFoundedGT (RevPrefix × RevPrefix) := RevPrefix.wellFoundedGT_prod
  let _ : WellFoundedGT (AdjoinTopQuantale (RevPrefix × RevPrefix)) := adjoinTop_wellFoundedGT
  let _ : IsCompactlyGenerated (AdjoinTopQuantale (RevPrefix × RevPrefix)) :=
    IsCompactlyGenerated.of_wellFoundedGT
  have _ : Nontrivial (RevPrefix × RevPrefix) := ⟨⟨⊤, ⊥, by
    intro h; have h1 : (⊤ : RevPrefix) = ⊥ := congrArg Prod.fst h
    rw [RevPrefix.top_eq, RevPrefix.bot_eq] at h1; exact RevPrefix.noConfusion h1⟩⟩
  have hnt_M : Nontrivial (AdjoinTopQuantale (RevPrefix × RevPrefix)) :=
    ⟨⟨⊤, ⊥, fun h ↦ by
      rw [← AdjoinTopQuantale.of_bot] at h
      exact (AdjoinTopQuantale.of_ne_top ⊥) h.symm⟩⟩
  have hsoc : socle (AdjoinTopQuantale (RevPrefix × RevPrefix)) = ⊥ := by
    rw [socle_def]
    have hemp : {x : AdjoinTopQuantale (RevPrefix × RevPrefix) | IsAtom x} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (adjoinTop_not_isAtom RevPrefix.not_isAtom_prod)
    rw [hemp, sSup_empty]
  have hbot_lt_of_top :
      (⊥ : AdjoinTopQuantale (RevPrefix × RevPrefix)) < AdjoinTopQuantale.of ⊤ := by
    rw [← AdjoinTopQuantale.of_bot, lt_iff_le_and_ne]
    exact ⟨AdjoinTopQuantale.of_le_of.mpr bot_le,
      fun h ↦ bot_ne_top (AdjoinTopQuantale.of_inj.mp h)⟩
  have hess_eq :
      sInf {x : AdjoinTopQuantale (RevPrefix × RevPrefix) | IsEssentialElement x} =
        AdjoinTopQuantale.of ⊤ := by
    refine le_antisymm (sInf_le adjoinTop_isEssentialElement_of_top) (le_sInf fun x hx ↦ ?_)
    rcases AdjoinTopQuantale.eq_top_or_exists_of x with rfl | ⟨p, rfl⟩
    · exact le_top
    · by_contra hnot
      have hp1 : p ≠ ⊤ := fun h ↦ hnot (by simp [h])
      by_cases hp0 : p = ⊥
      · subst hp0
        exact hx.ne_bot AdjoinTopQuantale.of_bot
      · have hnot_mu : ¬ IsMuElement (AdjoinTopQuantale.of p) :=
          adjoinTop_not_isMuElement_of_ne
            (fun _ h0 h1 ↦ RevPrefix.not_isMuElement_prod_of_ne_bot_ne_top h0 h1)
            (fun h ↦ hp0 (AdjoinTopQuantale.of_eq_bot_iff.mp h))
            (fun h ↦ hp1 (AdjoinTopQuantale.of_inj.mp h))
            (AdjoinTopQuantale.of_ne_top p)
        exact hnot_mu hx.isMuElement
  have hmu_eq : AdjoinTopQuantale.of (⊤ : RevPrefix × RevPrefix) ≤
      sInf {x : AdjoinTopQuantale (RevPrefix × RevPrefix) | x ≠ ⊥ ∧ IsMuElement x} := by
    refine le_sInf fun x ⟨hx0, hmu⟩ ↦ ?_
    rcases AdjoinTopQuantale.eq_top_or_exists_of x with rfl | ⟨p, rfl⟩
    · exact le_top
    · by_contra hnot
      have hp1 : p ≠ ⊤ := fun h ↦ hnot (by simp [h])
      exact adjoinTop_not_isMuElement_of_ne
        (fun _ h0 h1 ↦ RevPrefix.not_isMuElement_prod_of_ne_bot_ne_top h0 h1)
        hx0 (fun h ↦ hp1 (AdjoinTopQuantale.of_inj.mp h)) (AdjoinTopQuantale.of_ne_top p) hmu
  refine ⟨AdjoinTopQuantale (RevPrefix × RevPrefix), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hnt_M, ?_, hsoc, ?_, ?_⟩
  · exact adjoinTop_not_isModularLattice RevPrefix.not_isModularLattice_prod
  · rw [hess_eq, hsoc]; exact hbot_lt_of_top.ne.symm
  · rw [hsoc]; exact fun hle ↦ not_le_of_gt hbot_lt_of_top (hmu_eq.trans hle)

/-- Without modularity, the lattice-level statement of Proposition 3.19(2) fails on the compactly
generated nontrivial lattice `RevPrefix × RevPrefix` (which has no nonzero proper $\mu$-elements,
yet `socle = ⊥ ≠ ⊤`). -/
theorem not_socle_eq_top_of_forall_ne_bot_isProper_not_isMuElement_nonmodular :
    ∃ (L : Type) (_ : CompleteLattice L) (_ : IsCompactlyGenerated L) (_ : Nontrivial L),
      ¬ IsModularLattice L ∧
        (∀ x : L, x ≠ ⊥ → MultiplicativeLattice.IsProper x → ¬ IsMuElement x) ∧
        socle L ≠ ⊤ := by
  let _ : WellFoundedGT (RevPrefix × RevPrefix) := RevPrefix.wellFoundedGT_prod
  let _ : IsCompactlyGenerated (RevPrefix × RevPrefix) := IsCompactlyGenerated.of_wellFoundedGT
  have hnt : Nontrivial (RevPrefix × RevPrefix) := ⟨⟨⊤, ⊥, by
    intro h; have h1 : (⊤ : RevPrefix) = ⊥ := congrArg Prod.fst h
    rw [RevPrefix.top_eq, RevPrefix.bot_eq] at h1; exact RevPrefix.noConfusion h1⟩⟩
  refine ⟨RevPrefix × RevPrefix, inferInstance, inferInstance, hnt,
    RevPrefix.not_isModularLattice_prod, fun x hx0 hprop ↦ ?_, ?_⟩
  · exact RevPrefix.not_isMuElement_prod_of_ne_bot_ne_top hx0
      (ne_of_lt (MultiplicativeLattice.isProper_iff.mp hprop))
  · rw [socle_def]
    have hemp : {x : RevPrefix × RevPrefix | IsAtom x} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr RevPrefix.not_isAtom_prod
    rw [hemp, sSup_empty]; exact bot_ne_top

/-! ### Complemented Compactly Generated Non-Modular Lattice `InftyComplemented` -/

/-- Complemented compactly generated non-modular lattice $L_\infty$ (`bot`, strictly descending
chain `q 0 > q 1 > ...`, isolated middle element `m`, and `top`) refuting `[Cal00, Thm 6.7]`
without modularity (`socle L_∞ = m < ⊤`). -/
private inductive InftyComplemented : Type
  | bot : InftyComplemented
  | q : ℕ → InftyComplemented
  | m : InftyComplemented
  | top : InftyComplemented
  deriving DecidableEq

namespace InftyComplemented

private def le : InftyComplemented → InftyComplemented → Prop
  | bot, _ => True
  | _, top => True
  | m, m => True
  | q n, q k => k ≤ n
  | _, _ => False

private instance instLE : LE InftyComplemented := ⟨le⟩

private lemma le_def (a b : InftyComplemented) : (a ≤ b) = le a b := rfl

@[simp]
private lemma q_le_q_iff {n k : ℕ} : q n ≤ q k ↔ k ≤ n := Iff.rfl

private instance instPartialOrder : PartialOrder InftyComplemented where
  le := (· ≤ ·)
  le_refl a := by cases a <;> simp [le_def, le]
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp only [le_def, le] at hab hbc ⊢
    · exact hbc.trans hab
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp only [le_def, le] at hab hba ⊢
    · exact congrArg q (Nat.le_antisymm hba hab)

private noncomputable def sSupFun (s : Set InftyComplemented) : InftyComplemented :=
  let _ := Classical.propDecidable
  if top ∈ s then top
  else if m ∈ s then if ∃ n, q n ∈ s then top else m
  else if h : ∃ n, q n ∈ s then q (Nat.find h)
  else bot

private lemma isLUB_sSupFun (s : Set InftyComplemented) : IsLUB s (sSupFun s) := by
  classical
  dsimp only [sSupFun]
  split_ifs with htop hm hq1 hq2
  · refine ⟨fun x _ ↦ by cases x <;> trivial, fun y hy ↦ by
      have hty := hy htop; cases y <;> simp_all [le_def, le]⟩
  · obtain ⟨n, hn⟩ := hq1
    refine ⟨fun x _ ↦ by cases x <;> trivial, fun y hy ↦ ?_⟩
    have hmy := hy hm; have hqy := hy hn
    cases y <;> simp_all [le_def, le]
  · refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · cases x with
      | bot => trivial
      | m => trivial
      | q n => exact absurd ⟨n, hx⟩ hq1
      | top => exact absurd hx htop
    · exact hy hm
  · refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · cases x with
      | bot => trivial
      | m => exact absurd hx hm
      | top => exact absurd hx htop
      | q n => exact q_le_q_iff.mpr (Nat.find_min' hq2 hx)
    · have hfy := hy (Nat.find_spec hq2)
      cases y with
      | bot => simp [le_def, le] at hfy
      | m => simp [le_def, le] at hfy
      | top => trivial
      | q k =>
        exact q_le_q_iff.mpr (by
          by_contra hlt
          exact absurd (q_le_q_iff.mp hfy) hlt)
  · refine ⟨fun x hx ↦ ?_, fun y _ ↦ by cases y <;> trivial⟩
    cases x with
    | bot => trivial
    | m => exact absurd hx hm
    | top => exact absurd hx htop
    | q n => exact absurd ⟨n, hx⟩ hq2

private noncomputable instance instSupSet : SupSet InftyComplemented := ⟨sSupFun⟩

private noncomputable instance instCompleteLattice : CompleteLattice InftyComplemented :=
  completeLatticeOfSup InftyComplemented isLUB_sSupFun

@[simp]
private lemma bot_eq : (⊥ : InftyComplemented) = bot := by
  cases h : (⊥ : InftyComplemented) with
  | bot => rfl
  | q n =>
    exfalso; have hle : (⊥ : InftyComplemented) ≤ bot := bot_le
    rw [h] at hle; simp [le_def, le] at hle
  | m =>
    exfalso; have hle : (⊥ : InftyComplemented) ≤ bot := bot_le
    rw [h] at hle; simp [le_def, le] at hle
  | top =>
    exfalso; have hle : (⊥ : InftyComplemented) ≤ bot := bot_le
    rw [h] at hle; simp [le_def, le] at hle

@[simp]
private lemma top_eq : (⊤ : InftyComplemented) = top := by
  cases h : (⊤ : InftyComplemented) with
  | top => rfl
  | bot =>
    exfalso; have hle : m ≤ (⊤ : InftyComplemented) := le_top
    rw [h] at hle; simp [le_def, le] at hle
  | m =>
    exfalso; have hle : top ≤ (⊤ : InftyComplemented) := le_top
    rw [h] at hle; simp [le_def, le] at hle
  | q n =>
    exfalso; have hle : top ≤ (⊤ : InftyComplemented) := le_top
    rw [h] at hle; simp [le_def, le] at hle

private lemma acc_gt_q (n : ℕ) :
    Acc (fun a b : InftyComplemented ↦ b < a) (q n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine ⟨q n, fun b hb ↦ ?_⟩
    cases b with
    | bot => exact absurd hb.le (by simp [le_def, le])
    | m => exact absurd hb.le (by simp [le_def, le])
    | top =>
      exact ⟨top, fun c hc ↦ absurd (show c ≤ top from top_eq ▸ le_top) (not_le_of_gt hc)⟩
    | q k =>
      rcases lt_iff_le_and_ne.mp hb with ⟨hk, hne⟩
      exact ih k (lt_of_le_of_ne (q_le_q_iff.mp hk) fun h ↦ hne (by rw [h]))

private lemma acc_gt_of_ne_bot {x : InftyComplemented} (hx : x ≠ bot) :
    Acc (fun a b : InftyComplemented ↦ b < a) x := by
  cases x with
  | bot => exact absurd rfl hx
  | top =>
    exact ⟨top, fun b hb ↦ absurd (show b ≤ top from top_eq ▸ le_top) (not_le_of_gt hb)⟩
  | m =>
    refine ⟨m, fun b hb ↦ ?_⟩
    cases b with
    | bot => exact absurd hb.le (by simp [le_def, le])
    | m => exact absurd hb (lt_irrefl _)
    | q _ => exact absurd hb.le (by simp [le_def, le])
    | top =>
      exact ⟨top, fun c hc ↦ absurd (show c ≤ top from top_eq ▸ le_top) (not_le_of_gt hc)⟩
  | q n => exact acc_gt_q n

private lemma wellFoundedGT : WellFoundedGT InftyComplemented := by
  refine ⟨fun a ↦ ?_⟩
  by_cases ha : a = bot
  · subst ha
    refine ⟨bot, fun b hb ↦ acc_gt_of_ne_bot fun h ↦ by subst h; exact lt_irrefl _ hb⟩
  · exact acc_gt_of_ne_bot ha

private lemma complementedLattice : ComplementedLattice InftyComplemented := by
  refine ⟨fun x ↦ ?_⟩
  cases x with
  | bot => exact ⟨top, by rw [← bot_eq, ← top_eq]; exact isCompl_bot_top⟩
  | top => exact ⟨bot, by rw [← bot_eq, ← top_eq]; exact isCompl_top_bot⟩
  | m =>
    refine ⟨q 0, IsCompl.of_eq ?_ ?_⟩
    · refine le_bot_iff.mp ?_
      rw [bot_eq]
      cases hval : m ⊓ q 0 with
      | bot => trivial
      | _ =>
        have h1 : m ⊓ q 0 ≤ m := inf_le_left
        have h2 : m ⊓ q 0 ≤ q 0 := inf_le_right
        rw [hval] at h1 h2; simp_all [le_def, le]
    · refine top_le_iff.mp ?_
      rw [top_eq]
      cases hval : m ⊔ q 0 with
      | top => trivial
      | bot => exact absurd (hval ▸ (le_sup_left : m ≤ m ⊔ q 0)) (by simp [le_def, le])
      | m => exact absurd (hval ▸ (le_sup_right : q 0 ≤ m ⊔ q 0)) (by simp [le_def, le])
      | q n => exact absurd (hval ▸ (le_sup_left : m ≤ m ⊔ q 0)) (by simp [le_def, le])
  | q n =>
    refine ⟨m, IsCompl.of_eq ?_ ?_⟩
    · refine le_bot_iff.mp ?_
      rw [bot_eq]
      cases hval : q n ⊓ m with
      | bot => trivial
      | _ =>
        have h1 : q n ⊓ m ≤ q n := inf_le_left
        have h2 : q n ⊓ m ≤ m := inf_le_right
        rw [hval] at h1 h2; simp_all [le_def, le]
    · refine top_le_iff.mp ?_
      rw [top_eq]
      cases hval : q n ⊔ m with
      | top => trivial
      | bot => exact absurd (hval ▸ (le_sup_left : q n ≤ q n ⊔ m)) (by simp [le_def, le])
      | m => exact absurd (hval ▸ (le_sup_left : q n ≤ q n ⊔ m)) (by simp [le_def, le])
      | q k => exact absurd (hval ▸ (le_sup_right : m ≤ q n ⊔ m)) (by simp [le_def, le])

private lemma not_isModularLattice : ¬ IsModularLattice InftyComplemented := by
  intro hmod
  let x := q 1
  let y := m
  let z := q 0
  have hxz : x ≤ z := q_le_q_iff.mpr (Nat.zero_le 1)
  have hineq := sup_inf_le_assoc_of_le y hxz
  have hyz : y ⊓ z = bot := by
    cases hval : m ⊓ q 0 with
    | bot => rfl
    | _ =>
      have h1 : m ⊓ q 0 ≤ m := inf_le_left
      have h2 : m ⊓ q 0 ≤ q 0 := inf_le_right
      rw [hval] at h1 h2; simp_all [le_def, le]
  have hxy : x ⊔ y = top := by
    cases hval : q 1 ⊔ m with
    | top => rfl
    | bot => exact absurd (hval ▸ (le_sup_left : q 1 ≤ q 1 ⊔ m)) (by simp [le_def, le])
    | m => exact absurd (hval ▸ (le_sup_left : q 1 ≤ q 1 ⊔ m)) (by simp [le_def, le])
    | q k => exact absurd (hval ▸ (le_sup_right : m ≤ q 1 ⊔ m)) (by simp [le_def, le])
  rw [hxy, hyz, ← bot_eq, ← top_eq, top_inf_eq, sup_bot_eq] at hineq
  exact absurd (q_le_q_iff.mp hineq) (by decide)

private lemma socle_eq_m : socle InftyComplemented = m := by
  rw [socle_def]
  have hat : {x : InftyComplemented | IsAtom x} = {m} := by
    ext x
    change IsAtom x ↔ x = m
    constructor
    · intro hx
      cases x with
      | bot => exact absurd bot_eq.symm hx.1
      | m => rfl
      | top =>
        have hlt : m < top := lt_of_le_of_ne (by trivial) (by decide)
        rcases hx.le_iff.mp hlt.le with h0 | h1
        · rw [bot_eq] at h0; exact absurd h0 (by decide)
        · exact absurd h1 hlt.ne
      | q n =>
        have hlt : q (n + 1) < q n :=
          lt_of_le_of_ne (q_le_q_iff.mpr (Nat.le_succ n)) fun h ↦ by
            have h' : n + 1 = n := q.inj h
            omega
        rcases hx.le_iff.mp hlt.le with h0 | h1
        · rw [bot_eq] at h0; exact absurd h0 fun h' ↦ InftyComplemented.noConfusion h'
        · exact absurd h1 hlt.ne
    · rintro rfl
      refine ⟨by rw [bot_eq]; decide, fun y hy ↦ ?_⟩
      cases y with
      | bot => exact bot_eq.symm
      | m => exact absurd rfl hy.ne
      | q _ => exact absurd hy.le (by simp [le_def, le])
      | top => exact absurd hy.le (by simp [le_def, le])
  rw [hat, sSup_singleton]

end InftyComplemented

/-- Without modularity, `[Cal00, Thm 6.7]` (complemented compactly generated implies `socle = ⊤`)
fails on the complemented, compactly generated, nontrivial lattice `InftyComplemented`. -/
theorem not_socle_eq_top_of_complemented_compactlyGenerated_nonmodular :
    ∃ (L : Type) (_ : CompleteLattice L) (_ : ComplementedLattice L) (_ : IsCompactlyGenerated L)
      (_ : Nontrivial L), ¬ IsModularLattice L ∧ socle L ≠ ⊤ := by
  let _ : WellFoundedGT InftyComplemented := InftyComplemented.wellFoundedGT
  let _ : IsCompactlyGenerated InftyComplemented := IsCompactlyGenerated.of_wellFoundedGT
  let _ : ComplementedLattice InftyComplemented := InftyComplemented.complementedLattice
  have hnt : Nontrivial InftyComplemented := ⟨⟨.top, .bot, by decide⟩⟩
  refine ⟨InftyComplemented, inferInstance, inferInstance, inferInstance, hnt,
    InftyComplemented.not_isModularLattice, ?_⟩
  rw [InftyComplemented.socle_eq_m, InftyComplemented.top_eq]
  decide

end Papers.arxiv_2503_06739

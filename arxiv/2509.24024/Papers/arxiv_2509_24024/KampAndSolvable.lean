module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony W. Lin, Pablo Barcelo, "The Role of
   Logic and Automata in Understanding Transformers", arXiv:2509.24024,
   https://arxiv.org/abs/2509.24024. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24024.LocalDivisor
public import Papers.arxiv_2509_24024.Logics

import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Aperiodic and Solvable-Monoid Past-LTL Decomposition

Using the Diekert–Kufleitner local divisor and `PastLTLMod` relativization combinators from
`Papers.arxiv_2509_24024.LocalDivisor`, this module proves:

- `aperiodic_monoid_purePastDefinable`: languages recognized by finite aperiodic monoids are
  definable in pure Past-LTL (`PurePastDefinable`).
- `solvable_monoid_modPastDefinable`: languages recognized by finite monoids whose maximal
  subgroups are all solvable are definable in modular-counting Past-LTL (`ModPastDefinable`).
-/

public section

namespace Papers.arxiv_2509_24024

open scoped commutatorElement

open Cslib Cslib.Logic.WordMSO PastLTLMod

/-! ### Finite solvable groups via abelian quotients and Schreier telescoping -/

private theorem pow_mod_eq_pow {G : Type*} [Group G] [Fintype G] (x : G) (n : ℕ) :
    x ^ (n % Fintype.card G) = x ^ n := by
  have h1 : x ^ Fintype.card G = 1 := pow_card_eq_one
  conv_rhs => rw [← Nat.div_add_mod n (Fintype.card G), pow_add, pow_mul, h1, one_pow, one_mul]

private theorem abelian_hom_ofList_eq_prod {α G : Type*} [Fintype α] [DecidableEq α]
    [CommGroup G] [Fintype G] (f : FreeMonoid α →* G) (u : List α) :
    f (FreeMonoid.ofList u) = ∏ a : α, (f (FreeMonoid.of a)) ^ (u.count a % Fintype.card G) := by
  induction u with
  | nil => simp
  | cons b t ih =>
    have hcons : FreeMonoid.ofList (b :: t) = FreeMonoid.of b * FreeMonoid.ofList t := rfl
    rw [hcons, map_mul, ih]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
    conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
    rw [← mul_assoc]
    congr 1
    · rw [List.count_cons_self, pow_mod_eq_pow, pow_mod_eq_pow, ← pow_succ']
    · refine Finset.prod_congr rfl fun a ha => ?_
      have hne : a ≠ b := (Finset.mem_erase.mp ha).1
      rw [List.count_cons_of_ne (Ne.symm hne)]

private theorem count_take_eq_filter_card {α : Type*} [DecidableEq α] (w : List α)
    (i : Fin w.length) (a : α) :
    (w.take i.val).count a =
      (Finset.univ.filter (fun j : Fin w.length => j < i ∧ w[j] = a)).card := by
  let S := Finset.univ.filter (fun j : Fin w.length => j < i ∧ w[j] = a)
  have hlen : (w.take i.val).length = i.val := List.length_take_of_le (le_of_lt i.isLt)
  have h1 : (w.take i.val).count a =
      (Finset.univ.filter (fun j : Fin i.val => w[j.val]'(lt_trans j.isLt i.isLt) = a)).card := by
    rw [List.count_eq_length_filter]
    have htake : w.take i.val =
        List.ofFn (fun j : Fin i.val => w[j.val]'(lt_trans j.isLt i.isLt)) := by
      refine List.ext_getElem (by simp [hlen]) fun k hk1 hk2 => ?_
      simp [List.getElem_take, List.getElem_ofFn]
    rw [htake]
    clear htake hlen S
    let f : Fin i.val → α := fun j => w[j.val]'(lt_trans j.isLt i.isLt)
    change (List.filter (· == a) (List.ofFn f)).length =
      (Finset.univ.filter (fun j : Fin i.val => f j = a)).card
    have hof : List.ofFn f = (List.finRange i.val).map f :=
      List.ext_getElem (by simp) fun k hk1 hk2 => by simp
    rw [hof, List.filter_map, List.length_map]
    rw [show (Finset.univ.filter (fun j : Fin i.val => f j = a)).card =
        ((List.finRange i.val).filter (fun j => decide (f j = a))).length by
      have hnd : ((List.finRange i.val).filter (fun j => decide (f j = a))).Nodup :=
        (List.nodup_finRange _).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext j; simp]
    congr 1
  rw [h1]
  let emb : Fin i.val ↪ Fin w.length :=
    ⟨fun j => ⟨j.val, lt_trans j.isLt i.isLt⟩,
      fun a b hab => Fin.ext (by
        dsimp only at hab; exact congrArg (Fin.val : Fin w.length → ℕ) hab)⟩
  have hemb : ∀ j, emb j = ⟨j.val, lt_trans j.isLt i.isLt⟩ := fun _ => rfl
  have hmap : (Finset.univ.filter
      (fun j : Fin i.val => w[j.val]'(lt_trans j.isLt i.isLt) = a)).map emb = S := by
    ext j
    simp only [Finset.mem_map, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [hemb]; exact ⟨Fin.lt_def.mpr k.isLt, hk⟩
    · rintro ⟨hji, hja⟩
      exact ⟨⟨j.val, hji⟩, hja, by rw [hemb]⟩
  change _ = S.card
  rw [← hmap, Finset.card_map]

/-- Prefix definability in `IsPureModPast` for any finite abelian group. -/
private theorem abelian_group_prefix_modPast {α G : Type*} [Finite α] [CommGroup G] [Finite G]
    (f : FreeMonoid α →* G) (g : G) :
    ∃ φ : PastLTLMod α, IsPureModPast φ ∧
      ∀ (w : List α) (i : Fin w.length),
        φ.eval w i ↔ f (FreeMonoid.ofList (w.take (i.val + 1))) = g := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite G
  let q := Fintype.card G
  have hq : 0 < q := Fintype.card_pos
  let matchTuple (r : α → Fin q) : PastLTLMod α :=
    allList ((Finset.univ : Finset α).toList.map fun a =>
      PastLTLMod.or
        (PastLTLMod.and (.letter a) (.modCount q ((r a).val + q - 1) (.letter a)))
        (PastLTLMod.and (PastLTLMod.not (.letter a)) (.modCount q (r a).val (.letter a))))
  let goodTuples : List (α → Fin q) :=
    (Finset.univ.filter (fun r : α → Fin q =>
      (∏ a : α, (f (FreeMonoid.of a)) ^ (r a).val) = g)).toList
  let φ : PastLTLMod α := PastLTLMod.anyList (goodTuples.map matchTuple)
  refine ⟨φ, ?_, ?_⟩
  · refine IsAllowed.anyList (b := true) fun ψ hψ => ?_
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hψ
    refine IsAllowed.allList (b := true) fun χ hχ => ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hχ
    exact IsAllowed.or (b := true)
      (IsAllowed.and (b := true) trivial ⟨hq, trivial⟩)
      (IsAllowed.and (b := true) (IsAllowed.not (b := true) trivial) ⟨hq, trivial⟩)
  · intro w i
    have hmatch : ∀ r : α → Fin q, (matchTuple r).eval w i ↔
        ∀ a : α, (w.take (i.val + 1)).count a % q = (r a).val := by
      intro r
      simp only [matchTuple, eval_allList, List.mem_map, Finset.mem_toList, Finset.mem_univ,
        true_and]
      constructor
      · intro h a
        have ha := h _ ⟨a, rfl⟩
        rw [List.take_succ_eq_append_getElem i.isLt, List.count_append,
          count_take_eq_filter_card w i a]
        set cnt := (Finset.univ.filter (fun j : Fin w.length => j < i ∧ w[j] = a)).card
        have hmod_ev : ∀ p m, (PastLTLMod.modCount p m (.letter a)).eval w i ↔ cnt % p = m % p := by
          intro p m
          change (Finset.univ.filter (fun j : Fin w.length =>
              j < i ∧ (PastLTLMod.letter a).eval w j)).card % p = m % p ↔ cnt % p = m % p
          have hc : (Finset.univ.filter (fun j : Fin w.length =>
              j < i ∧ (PastLTLMod.letter a).eval w j)).card = cnt := by
            dsimp only [cnt]; congr 1
          rw [hc]
        simp only [eval_or, eval_and, eval_not, hmod_ev] at ha
        change (w[i] = a ∧ cnt % q = ((r a).val + q - 1) % q) ∨
          (¬ w[i] = a ∧ cnt % q = (r a).val % q) at ha
        by_cases hwa : w[i] = a
        · rcases ha with ⟨_, hmod⟩ | ⟨hne, _⟩
          · have hcnt1 : [w[i.val]].count a = 1 := by
              have hwi : w[i.val] = a := hwa
              simp [hwi]
            rw [hcnt1, ← Nat.mod_add_mod, hmod, Nat.mod_add_mod]
            have : (r a).val + q - 1 + 1 = (r a).val + q := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (r a).isLt]
          · exact (hne hwa).elim
        · rcases ha with ⟨heq, _⟩ | ⟨_, hmod⟩
          · exact (hwa heq).elim
          · have hcnt0 : [w[i.val]].count a = 0 := by
              have hwi : w[i.val] ≠ a := hwa
              simp [hwi]
            rw [hcnt0, add_zero, hmod, Nat.mod_eq_of_lt (r a).isLt]
      · rintro h _ ⟨a, rfl⟩
        have ha := h a
        rw [List.take_succ_eq_append_getElem i.isLt, List.count_append,
          count_take_eq_filter_card w i a] at ha
        set cnt := (Finset.univ.filter (fun j : Fin w.length => j < i ∧ w[j] = a)).card
        have hmod_ev : ∀ p m, (PastLTLMod.modCount p m (.letter a)).eval w i ↔ cnt % p = m % p := by
          intro p m
          change (Finset.univ.filter (fun j : Fin w.length =>
              j < i ∧ (PastLTLMod.letter a).eval w j)).card % p = m % p ↔ cnt % p = m % p
          have hc : (Finset.univ.filter (fun j : Fin w.length =>
              j < i ∧ (PastLTLMod.letter a).eval w j)).card = cnt := by
            dsimp only [cnt]; congr 1
          rw [hc]
        simp only [eval_or, eval_and, eval_not, hmod_ev]
        change (w[i] = a ∧ cnt % q = ((r a).val + q - 1) % q) ∨
          (¬ w[i] = a ∧ cnt % q = (r a).val % q)
        by_cases hwa : w[i] = a
        · left
          refine ⟨hwa, ?_⟩
          have hcnt1 : [w[i.val]].count a = 1 := by
            have hwi : w[i.val] = a := hwa
            simp [hwi]
          rw [hcnt1] at ha
          have hsub : (cnt + 1 + (q - 1)) % q = ((r a).val + (q - 1)) % q := by
            calc (cnt + 1 + (q - 1)) % q
                = ((cnt + 1) % q + (q - 1)) % q := (Nat.mod_add_mod _ _ _).symm
              _ = ((r a).val + (q - 1)) % q := by rw [ha]
          have h1 : cnt + 1 + (q - 1) = cnt + q := by omega
          have h2 : (r a).val + (q - 1) = (r a).val + q - 1 := by omega
          rw [h1, Nat.add_mod_right, h2] at hsub
          exact hsub
        · right
          refine ⟨hwa, ?_⟩
          have hcnt0 : [w[i.val]].count a = 0 := by
            have hwi : w[i.val] ≠ a := hwa
            simp [hwi]
          rw [hcnt0, add_zero] at ha
          rw [ha, Nat.mod_eq_of_lt (r a).isLt]
    simp only [φ, eval_anyList, List.mem_map, goodTuples, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨r, hprod, rfl⟩, hr⟩
      have hcnt := (hmatch r).mp hr
      rw [abelian_hom_ofList_eq_prod f (w.take (i.val + 1))]
      have : (∏ a : α, (f (FreeMonoid.of a)) ^ ((w.take (i.val + 1)).count a % q)) =
          ∏ a : α, (f (FreeMonoid.of a)) ^ (r a).val :=
        Finset.prod_congr rfl fun a _ => by rw [hcnt a]
      rw [this, hprod]
    · intro hfg
      let r : α → Fin q := fun a => ⟨(w.take (i.val + 1)).count a % q, Nat.mod_lt _ hq⟩
      refine ⟨matchTuple r, ⟨r, ?_, rfl⟩, (hmatch r).mpr fun _ => rfl⟩
      rw [← hfg, abelian_hom_ofList_eq_prod f (w.take (i.val + 1))]

/-- Prefix definability in `IsPureModPast` for every finite solvable group `G`, proved by strong
induction on `|G|` via the abelian quotient `G ⧸ [G, G]` and Schreier telescoping. -/
private theorem solvable_group_prefix_modPast.{u} :
    ∀ (k : ℕ) {α G : Type u} [Finite α] [Group G] [Fintype G] [Group.IsSolvable G],
      Fintype.card G = k →
      ∀ (f : FreeMonoid α →* G) (g : G),
        ∃ φ : PastLTLMod α, IsPureModPast φ ∧
          ∀ (w : List α) (i : Fin w.length),
            φ.eval w i ↔ f (FreeMonoid.ofList (w.take (i.val + 1))) = g := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro α G _ _ _ _ hk f g
    classical
    by_cases hsub : Subsingleton G
    · refine ⟨PastLTLMod.top, IsAllowed.top true, fun _ _ => ?_⟩
      simp [Subsingleton.elim _ g]
    · have hnt : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
      let N : Subgroup G := commutator G
      have hNlt : N < ⊤ := Group.IsSolvable.commutator_lt_top_of_nontrivial G
      have hNcard : Fintype.card N < k := by
        rw [← hk]
        have h1 : Fintype.card N < Fintype.card G := by
          have hsub_ne : (Finset.univ.map (Function.Embedding.subtype (· ∈ N))) ⊂ Finset.univ := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.subset_univ _, fun heq => ?_⟩
            apply hNlt.ne
            ext x
            simp only [Subgroup.mem_top, iff_true]
            have hx : x ∈ Finset.univ.map (Function.Embedding.subtype (· ∈ N)) :=
              heq ▸ Finset.mem_univ x
            obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_map.mp hx
            exact hy
          have hlt := Finset.card_lt_card hsub_ne
          simpa using hlt
        exact h1
      -- Abelian quotient `A = G ⧸ N`.
      let π : G →* G ⧸ N := QuotientGroup.mk' N
      let commA : CommGroup (G ⧸ N) :=
        { (inferInstance : Group (G ⧸ N)) with
          mul_comm := fun x y => by
            obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N x
            obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N y
            change (QuotientGroup.mk (a * b) : G ⧸ N) = QuotientGroup.mk (b * a)
            rw [QuotientGroup.eq]
            have hmem : (a * b)⁻¹ * (b * a) = ⁅b⁻¹, a⁻¹⁆ := by
              rw [commutatorElement_def]; group
            rw [hmem]
            exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _) }
      let fA : FreeMonoid α →* G ⧸ N := π.comp f
      -- Formulas for `fA` on `w.take (i + 1)` and `w.take i`.
      have hA_ex : ∀ q : G ⧸ N, ∃ φ : PastLTLMod α, IsPureModPast φ ∧
          ∀ (w : List α) (i : Fin w.length),
            φ.eval w i ↔ fA (FreeMonoid.ofList (w.take (i.val + 1))) = q := fun q =>
        @abelian_group_prefix_modPast α (G ⧸ N) _ commA _ fA q
      choose φA hφA_pure hφA_eval using hA_ex
      let ψA (q : G ⧸ N) : PastLTLMod α :=
        if q = 1 then PastLTLMod.or (PastLTLMod.not (.prev PastLTLMod.top)) (.prev (φA 1))
        else .prev (φA q)
      have hψA_pure : ∀ q, IsPureModPast (ψA q) := fun q => by
        dsimp only [ψA]
        split_ifs
        · exact IsAllowed.or (b := true)
            (IsAllowed.not (b := true) (IsAllowed.top true)) (hφA_pure 1)
        · exact hφA_pure q
      have hψA_eval : ∀ (q : G ⧸ N) (w : List α) (i : Fin w.length),
          (ψA q).eval w i ↔ fA (FreeMonoid.ofList (w.take i.val)) = q := by
        intro q w i
        dsimp only [ψA]
        split_ifs with hq1
        · subst hq1
          simp only [eval_or, eval_not, PastLTLMod.eval_prev, eval_top]
          by_cases hi0 : i.val = 0
          · simp [hi0]
          · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
            simp only [hipos, exists_true_left, not_true_eq_false, false_or, hφA_eval]
            have : i.val - 1 + 1 = i.val := by omega
            rw [this]
        · simp only [PastLTLMod.eval_prev]
          by_cases hi0 : i.val = 0
          · simp [hi0, Ne.symm hq1]
          · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
            simp only [hipos, exists_true_left, hφA_eval]
            have : i.val - 1 + 1 = i.val := by omega
            rw [this]
      -- Section `sec : G ⧸ N → G` with `π (sec q) = q` and `sec 1 = 1`.
      let sec : G ⧸ N → G := fun q =>
        if q = 1 then 1 else (QuotientGroup.mk'_surjective N q).choose
      have hsec_one : sec 1 = 1 := by simp only [sec, ↓reduceIte]
      have hsec_π : ∀ q : G ⧸ N, π (sec q) = q := fun q => by
        dsimp only [sec]
        split_ifs with hq1
        · rw [hq1, map_one]
        · exact (QuotientGroup.mk'_surjective N q).choose_spec
      -- Schreier cocycle into `N`: `cocycle (q, a) = sec q * f(a) * (sec (q * π(f a)))⁻¹ ∈ N`.
      let cocycle : (G ⧸ N) × α → N := fun ⟨q, a⟩ =>
        ⟨sec q * f (FreeMonoid.of a) * (sec (q * π (f (FreeMonoid.of a))))⁻¹, by
          have hker : π (sec q * f (FreeMonoid.of a) *
              (sec (q * π (f (FreeMonoid.of a))))⁻¹) = 1 := by
            rw [map_mul, map_mul, map_inv, hsec_π, hsec_π, mul_inv_cancel]
          exact (QuotientGroup.eq_one_iff _).mp hker⟩
      let hN : FreeMonoid ((G ⧸ N) × α) →* N := FreeMonoid.lift cocycle
      -- Apply IH to `N` (`|N| < k`).
      have hN_ex : ∀ n : N, ∃ θ : PastLTLMod ((G ⧸ N) × α), IsPureModPast θ ∧
          ∀ (v : List ((G ⧸ N) × α)) (i : Fin v.length),
            θ.eval v i ↔ hN (FreeMonoid.ofList (v.take (i.val + 1))) = n := fun n =>
        ih (Fintype.card N) hNcard rfl hN n
      choose θN hθN_pure hθN_eval using hN_ex
      -- Substitution sending `(q, a)` to `ψA q ∧ letter a`.
      let subMap : (G ⧸ N) × α → PastLTLMod α := fun ⟨q, a⟩ =>
        PastLTLMod.and (ψA q) (.letter a)
      have hsub_pure : ∀ p, IsPureModPast (subMap p) := fun ⟨q, _⟩ =>
        IsAllowed.and (b := true) (hψA_pure q) trivial
      -- Combine `(n : N, q' : G ⧸ N)` with `n.1 * sec q' = g`.
      let goodPairs : List (N × (G ⧸ N)) :=
        (Finset.univ.filter (fun p : N × (G ⧸ N) => p.1.1 * sec p.2 = g)).toList
      let φ : PastLTLMod α :=
        PastLTLMod.anyList (goodPairs.map fun ⟨n, q'⟩ =>
          PastLTLMod.and (subst subMap (θN n)) (φA q'))
      refine ⟨φ, ?_, ?_⟩
      · refine IsAllowed.anyList (b := true) fun χ hχ => ?_
        obtain ⟨⟨n, q'⟩, _, rfl⟩ := List.mem_map.mp hχ
        exact IsAllowed.and (b := true)
          (isAllowed_subst (b := true) hsub_pure (hθN_pure n)) (hφA_pure q')
      · intro w i
        -- Build the tagged word `v : List ((G ⧸ N) × α)` of length `w.length`.
        let v : List ((G ⧸ N) × α) :=
          List.ofFn fun j : Fin w.length => (fA (FreeMonoid.ofList (w.take j.val)), w[j])
        have hvlen : v.length = w.length := List.length_ofFn
        have hvmatch : ∀ (p : (G ⧸ N) × α) (j : Fin w.length),
            (subMap p).eval w j ↔ v[Fin.cast hvlen.symm j] = p := by
          rintro ⟨q, a⟩ j
          rw [show v[Fin.cast hvlen.symm j] = (fA (FreeMonoid.ofList (w.take j.val)), w[j]) from by
            simp [v, List.getElem_ofFn]]
          simp only [subMap, eval_and, hψA_eval, PastLTLMod.eval_letter, Prod.mk.injEq]
        -- Schreier telescoping: `((hN (v.take t)).1) * sec (fA (w.take t)) = f (w.take t)`.
        have htelescope : ∀ t : ℕ, t ≤ w.length →
            (hN (FreeMonoid.ofList (v.take t))).1 * sec (fA (FreeMonoid.ofList (w.take t))) =
              f (FreeMonoid.ofList (w.take t)) := by
          intro t ht
          induction t with
          | zero => simp [hsec_one]
          | succ t iht =>
            have hlt : t < w.length := by omega
            have hvlt : t < v.length := by rw [hvlen]; exact hlt
            rw [List.take_succ_eq_append_getElem hvlt, List.take_succ_eq_append_getElem hlt]
            have h1 : FreeMonoid.ofList (v.take t ++ [v[t]]) =
                FreeMonoid.ofList (v.take t) * FreeMonoid.of v[t] := by
              rw [FreeMonoid.ofList_append]; rfl
            have h2 : FreeMonoid.ofList (w.take t ++ [w[t]]) =
                FreeMonoid.ofList (w.take t) * FreeMonoid.of w[t] := by
              rw [FreeMonoid.ofList_append]; rfl
            rw [h1, h2, map_mul, map_mul, map_mul]
            have hvget : v[t] = (fA (FreeMonoid.ofList (w.take t)), w[t]) := by
              simp [v, List.getElem_ofFn]
            rw [hvget]
            change (hN (FreeMonoid.ofList (v.take t))).1 *
              (sec (fA (FreeMonoid.ofList (w.take t))) * f (FreeMonoid.of w[t]) *
                (sec (fA (FreeMonoid.ofList (w.take t)) * π (f (FreeMonoid.of w[t]))))⁻¹) *
              sec (fA (FreeMonoid.ofList (w.take t)) * fA (FreeMonoid.of w[t])) =
              f (FreeMonoid.ofList (w.take t)) * f (FreeMonoid.of w[t])
            have hfA_of : fA (FreeMonoid.of w[t]) = π (f (FreeMonoid.of w[t])) := rfl
            rw [hfA_of]
            calc (hN (FreeMonoid.ofList (v.take t))).1 *
                  (sec (fA (FreeMonoid.ofList (w.take t))) * f (FreeMonoid.of w[t]) *
                    (sec (fA (FreeMonoid.ofList (w.take t)) * π (f (FreeMonoid.of w[t]))))⁻¹) *
                  sec (fA (FreeMonoid.ofList (w.take t)) * π (f (FreeMonoid.of w[t])))
                = ((hN (FreeMonoid.ofList (v.take t))).1 *
                    sec (fA (FreeMonoid.ofList (w.take t)))) * f (FreeMonoid.of w[t]) *
                  ((sec (fA (FreeMonoid.ofList (w.take t)) * π (f (FreeMonoid.of w[t]))))⁻¹ *
                    sec (fA (FreeMonoid.ofList (w.take t)) * π (f (FreeMonoid.of w[t])))) := by
                  group
              _ = f (FreeMonoid.ofList (w.take t)) * f (FreeMonoid.of w[t]) := by
                  rw [iht (by omega), inv_mul_cancel, mul_one]
        simp only [φ, eval_anyList, List.mem_map, goodPairs, Finset.mem_toList, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, ⟨⟨n, q'⟩, hng, rfl⟩, hand⟩
          obtain ⟨hsub_ev, hq'_ev⟩ := (eval_and w _ _ i).mp hand
          rw [eval_subst subMap w v hvlen hvmatch, hθN_eval] at hsub_ev
          simp only [Fin.val_cast] at hsub_ev
          rw [hφA_eval] at hq'_ev
          have ht := htelescope (i.val + 1) i.isLt
          rw [← ht, hsub_ev, hq'_ev, hng]
        · intro hfg
          let n₀ : N := hN (FreeMonoid.ofList (v.take (i.val + 1)))
          let q₀ : G ⧸ N := fA (FreeMonoid.ofList (w.take (i.val + 1)))
          refine ⟨PastLTLMod.and (subst subMap (θN n₀)) (φA q₀),
            ⟨(n₀, q₀), ?_, rfl⟩, (eval_and w _ _ i).mpr ⟨?_, ?_⟩⟩
          · exact (htelescope (i.val + 1) i.isLt).trans hfg
          · rw [eval_subst subMap w v hvlen hvmatch, hθN_eval]; rfl
          · rw [hφA_eval]

/-! ### Diekert–Kufleitner unified induction on `(|M|, |α|)` -/

/-- Monoid class predicate: `IsAperiodicMonoid` when `allowMod = false`, `EverySubgroupSolvable`
when `allowMod = true`. -/
private def MonoidOk (allowMod : Bool) (M : Type*) [Monoid M] : Prop :=
  if allowMod then EverySubgroupSolvable M else IsAperiodicMonoid M

private theorem monoidOk_localDivisor {allowMod : Bool} {M : Type*} [Monoid M] [Finite M] (c : M)
    (hM : MonoidOk allowMod M) : MonoidOk allowMod (LocalDivisor c) := by
  cases allowMod with
  | false => exact isAperiodicMonoid_localDivisor c hM
  | true => exact everySubgroupSolvable_localDivisor c hM

/-- Helper: when every letter maps into `Units M`, prefix values are definable in `IsAllowed`. -/
private theorem all_units_prefix.{u} {allowMod : Bool} {α M : Type u} [Finite α] [Monoid M]
    [Finite M] (hM : MonoidOk allowMod M) (h : FreeMonoid α →* M)
    (hunits : ∀ a : α, IsUnit (h (FreeMonoid.of a))) (m : M) :
    ∃ φ : PastLTLMod α, IsAllowed allowMod φ ∧
      ∀ (w : List α) (i : Fin w.length),
        φ.eval w i ↔ h (FreeMonoid.ofList (w.take (i.val + 1))) = m := by
  classical
  let hU : FreeMonoid α →* Units M := FreeMonoid.lift fun a => (hunits a).unit
  have hU_val : ∀ u : FreeMonoid α, (hU u : M) = h u := by
    intro u
    induction u using FreeMonoid.inductionOn with
    | one => simp [hU]
    | of a => simp [hU]
    | mul x y ihx ihy => simp only [map_mul, Units.val_mul, ihx, ihy]
  -- `Units M` embeds isomorphically into `Units (LocalMonoid 1 (one_mul 1))`.
  let e1 : Units M ≃* Units (LocalMonoid (1 : M) (one_mul 1)) :=
    { toFun := fun u =>
        ⟨⟨u.1, one_mul _, mul_one _⟩, ⟨u.2, one_mul _, mul_one _⟩,
          LocalMonoid.ext u.3, LocalMonoid.ext u.4⟩
      invFun := fun u =>
        ⟨u.1.val, u.2.val, congrArg LocalMonoid.val u.3, congrArg LocalMonoid.val u.4⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  cases allowMod with
  | false =>
    have hsub1 : Subsingleton (Units (LocalMonoid (1 : M) (one_mul 1))) :=
      hM.subsingleton_localUnits 1 (one_mul 1)
    have hsubU : Subsingleton (Units M) := e1.injective.subsingleton
    have hval1 : ∀ u : FreeMonoid α, h u = 1 := fun u => by
      rw [← hU_val u, Subsingleton.elim (hU u) 1]; rfl
    by_cases hm1 : m = 1
    · subst hm1
      exact ⟨PastLTLMod.top, IsAllowed.top false, fun w i => by simp [hval1]⟩
    · exact ⟨.falsum, trivial, fun w i => by simp [PastLTLMod.eval_falsum, hval1, Ne.symm hm1]⟩
  | true =>
    have hsol1 : Group.IsSolvable (Units (LocalMonoid (1 : M) (one_mul 1))) :=
      hM 1 (one_mul 1)
    have hsolU : Group.IsSolvable (Units M) :=
      Group.isSolvable_of_isSolvable_injective (f := e1.toMonoidHom) e1.injective
    have := Fintype.ofFinite (Units M)
    by_cases hmU : ∃ u : Units M, (u : M) = m
    · obtain ⟨u, rfl⟩ := hmU
      obtain ⟨φ, hφp, hφe⟩ := solvable_group_prefix_modPast (Fintype.card (Units M)) rfl hU u
      refine ⟨φ, hφp, fun w i => ?_⟩
      rw [hφe w i, ← hU_val]
      exact ⟨fun heq => by rw [heq], fun heq => Units.ext heq⟩
    · refine ⟨.falsum, trivial, fun w i => ?_⟩
      simp only [PastLTLMod.eval_falsum, false_iff]
      intro heq
      exact hmU ⟨hU (FreeMonoid.ofList (w.take (i.val + 1))), (hU_val _).trans heq⟩

private theorem freeMonoid_map_ofList {α β : Type*} (f : α → β) (l : List α) :
    FreeMonoid.map f (FreeMonoid.ofList l) = FreeMonoid.ofList (l.map f) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    change FreeMonoid.map f (FreeMonoid.of a * FreeMonoid.ofList t) =
      FreeMonoid.of (f a) * FreeMonoid.ofList (t.map f)
    rw [map_mul, FreeMonoid.map_of, ih]

private theorem pastLTL_eval_take {α : Type*} (ψ : PastLTLMod α) (v : List α) (t : ℕ)
    (_ht : t < v.length) (j : Fin (v.take (t + 1)).length) :
    ψ.eval (v.take (t + 1)) j ↔
      ψ.eval v ⟨j.val, by have := j.isLt; simp at this; omega⟩ := by
  induction ψ generalizing j with
  | letter b => simp [PastLTLMod.eval_letter, List.getElem_take]
  | mon U => simp [PastLTLMod.eval_mon]
  | falsum => rfl
  | imp φ₁ φ₂ ih₁ ih₂ => simp [PastLTLMod.eval_imp, ih₁ j, ih₂ j]
  | prev φ ih =>
    simp only [PastLTLMod.eval_prev]
    constructor <;> rintro ⟨hp, hφ⟩
    · exact ⟨hp, (ih ⟨j.val - 1, by omega⟩).mp hφ⟩
    · exact ⟨hp, (ih ⟨j.val - 1, by omega⟩).mpr hφ⟩
  | since φ₁ φ₂ ih₁ ih₂ =>
    simp only [PastLTLMod.eval_since]
    constructor
    · rintro ⟨j₁, hj₁, hψ, hall⟩
      refine ⟨⟨j₁.val, by have := j₁.isLt; simp at this; omega⟩, hj₁,
        (ih₂ j₁).mp hψ, fun r hr₁ hr₂ => ?_⟩
      have hr₂v : r.val < j.val := Fin.lt_def.mp hr₂
      have hrlt : r.val < (v.take (t + 1)).length := lt_trans hr₂v j.isLt
      exact (ih₁ ⟨r.val, hrlt⟩).mp (hall ⟨r.val, hrlt⟩ hr₁ (Fin.lt_def.mpr hr₂v))
    · rintro ⟨j₁, hj₁, hψ, hall⟩
      have hj₁v : j₁.val < j.val := Fin.lt_def.mp hj₁
      have hj₁' : j₁.val < (v.take (t + 1)).length := lt_trans hj₁v j.isLt
      refine ⟨⟨j₁.val, hj₁'⟩, Fin.lt_def.mpr hj₁v, (ih₂ ⟨j₁.val, hj₁'⟩).mpr hψ, fun r hr₁ hr₂ => ?_⟩
      exact (ih₁ r).mpr (hall ⟨r.val, by have := r.isLt; simp at this; omega⟩ hr₁ hr₂)
  | modCount p r φ ih =>
    classical
    simp only [PastLTLMod.eval_modCount]
    let emb : Fin (v.take (t + 1)).length ↪ Fin v.length :=
      ⟨fun u => ⟨u.val, by have := u.isLt; simp at this; omega⟩,
        fun x y hxy => Fin.ext (by
          dsimp only at hxy; exact congrArg (Fin.val : Fin v.length → ℕ) hxy)⟩
    have hemb : ∀ u, emb u = ⟨u.val, by have := u.isLt; simp at this; omega⟩ := fun _ => rfl
    have hmap : (Finset.univ.filter (fun u : Fin (v.take (t + 1)).length =>
          u < j ∧ φ.eval (v.take (t + 1)) u)).map emb =
        Finset.univ.filter (fun u : Fin v.length =>
          u < ⟨j.val, by have := j.isLt; simp at this; omega⟩ ∧ φ.eval v u) := by
      ext u
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, ⟨hxj, hxφ⟩, rfl⟩
        rw [hemb]; exact ⟨hxj, (ih x).mp hxφ⟩
      · rintro ⟨huj, huφ⟩
        have huv : u.val < j.val := Fin.lt_def.mp huj
        have hu' : u.val < (v.take (t + 1)).length := lt_trans huv j.isLt
        exact ⟨⟨u.val, hu'⟩, ⟨Fin.lt_def.mpr huv, (ih ⟨u.val, hu'⟩).mpr huφ⟩, by rw [hemb]⟩
    rw [← hmap, Finset.card_map]

private theorem exists_first_letter {α : Type*} (w : List α) (a : α) (i : Fin w.length)
    (hex : ∃ j : Fin w.length, j ≤ i ∧ w[j] = a) :
    ∃ j₁ : Fin w.length, j₁ ≤ i ∧ w[j₁] = a ∧ ∀ k : Fin w.length, k < j₁ → w[k] ≠ a := by
  classical
  let S := Finset.univ.filter (fun j : Fin w.length => j ≤ i ∧ w[j] = a)
  have hSne : S.Nonempty := by
    obtain ⟨j, hji, hja⟩ := hex
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hja⟩⟩
  let j₁ := S.min' hSne
  have hj₁ := Finset.mem_filter.mp (Finset.min'_mem S hSne)
  refine ⟨j₁, hj₁.2.1, hj₁.2.2, fun k hkj hka => ?_⟩
  have hkS : k ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, le_of_lt (lt_of_lt_of_le hkj hj₁.2.1), hka⟩
  exact not_le_of_gt hkj (Finset.min'_le S k hkS)

private theorem exists_last_letter {α : Type*} (w : List α) (a : α) (i : Fin w.length)
    (hex : ∃ j : Fin w.length, j ≤ i ∧ w[j] = a) :
    ∃ j₂ : Fin w.length, j₂ ≤ i ∧ w[j₂] = a ∧
      ∀ k : Fin w.length, j₂ < k → k ≤ i → w[k] ≠ a := by
  classical
  let S := Finset.univ.filter (fun j : Fin w.length => j ≤ i ∧ w[j] = a)
  have hSne : S.Nonempty := by
    obtain ⟨j, hji, hja⟩ := hex
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hja⟩⟩
  let j₂ := S.max' hSne
  have hj₂ := Finset.mem_filter.mp (Finset.max'_mem S hSne)
  refine ⟨j₂, hj₂.2.1, hj₂.2.2, fun k hjk hki hka => ?_⟩
  have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki, hka⟩
  exact not_le_of_gt hjk (Finset.le_max' S k hkS)

private theorem take_succ_split {α : Type*} (w : List α) (i : Fin w.length) (p : ℕ)
    (hp : p ≤ i.val) :
    w.take (i.val + 1) = w.take p ++ (w.drop p).take (i.val - p + 1) := by
  refine List.ext_getElem (by simp [List.length_take]; omega) fun k hk1 hk2 => ?_
  rw [List.getElem_take]
  by_cases hkp : k < p
  · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_take, List.getElem_drop]
    congr 1; simp [List.length_take]; omega

private theorem list_slice_two_a {α : Type*} (w : List α) (a : α) (j₀ j₁ : Fin w.length)
    (hlt : j₀.val < j₁.val) (h0 : w[j₀] = a) (h1 : w[j₁] = a) :
    (w.drop j₀.val).take (j₁.val - j₀.val + 1) =
      [a] ++ (w.drop (j₀.val + 1)).take (j₁.val - (j₀.val + 1)) ++ [a] := by
  refine List.ext_getElem (by simp [List.length_take]; omega) fun r hr1 hr2 => ?_
  simp only [List.length_take, List.length_drop, lt_inf_iff] at hr1
  rw [List.getElem_take, List.getElem_drop]
  by_cases hr0 : r = 0
  · subst hr0; simp only [add_zero, List.cons_append, List.getElem_cons_zero]; exact h0
  · by_cases hrlast : r = j₁.val - j₀.val
    · rw [List.getElem_append_right (by simp [List.length_take]; omega)]
      have hidx : j₀.val + r = j₁.val := by omega
      simp only [List.getElem_singleton]
      exact (by simpa [hidx] using h1)
    · rw [List.getElem_append_left (by simp [List.length_take]; omega),
        List.getElem_append_right (by simp; omega), List.getElem_take, List.getElem_drop]
      congr 1; simp; omega

private theorem list_slice_three_a {α : Type*} (w : List α) (a : α) (j₀ j₁ j₂ : Fin w.length)
    (h01 : j₀.val ≤ j₁.val) (h12 : j₁.val < j₂.val) (h1 : w[j₁] = a) (h2 : w[j₂] = a) :
    (w.drop j₀.val).take (j₂.val - j₀.val + 1) =
      (w.drop j₀.val).take (j₁.val - j₀.val) ++ [a] ++
        (w.drop (j₁.val + 1)).take (j₂.val - (j₁.val + 1)) ++ [a] := by
  let d1 := j₁.val - j₀.val
  refine List.ext_getElem (by simp [List.length_take]; omega) fun r hr1 hr2 => ?_
  simp only [List.length_take, List.length_drop, lt_inf_iff] at hr1
  rw [List.getElem_take, List.getElem_drop]
  by_cases hc1 : r < d1
  · rw [List.getElem_append_left (by simp [List.length_take]; omega),
      List.getElem_append_left (by simp [List.length_take]; omega),
      List.getElem_append_left (by simp [List.length_take]; omega),
      List.getElem_take, List.getElem_drop]
  · by_cases hc2 : r = d1
    · rw [List.getElem_append_left (by simp [List.length_take]; omega),
        List.getElem_append_left (by simp [List.length_take]; omega),
        List.getElem_append_right (by simp [List.length_take]; omega)]
      have hidx : j₀.val + r = j₁.val := by omega
      simp only [List.getElem_singleton]
      exact (by simpa [hidx] using h1)
    · by_cases hc3 : r < j₂.val - j₀.val
      · rw [List.getElem_append_left (by simp [List.length_take]; omega),
          List.getElem_append_right (by simp [List.length_take]; omega),
          List.getElem_take, List.getElem_drop]
        congr 1; simp [List.length_take]; omega
      · rw [List.getElem_append_right (by simp [List.length_take]; omega)]
        have hidx : j₀.val + r = j₂.val := by omega
        simp only [List.getElem_singleton]
        exact (by simpa [hidx] using h2)

private abbrev nonFirstMask {α : Type*} (a : α) : PastLTLMod α :=
  PastLTLMod.and (.letter a) (PastLTLMod.once (.letter a))

private theorem localDivisor_telescoping {α M : Type*} [Monoid M]
    (h : FreeMonoid α →* M) (a : α) (w : List α)
    (prevAIdx : Fin (maskPositions w (nonFirstMask a)).length → Fin w.length)
    (hpos_isA : ∀ t : Fin (maskPositions w (nonFirstMask a)).length,
      w[(maskPositions w (nonFirstMask a))[t]] = a)
    (hprevA_spec : ∀ t : Fin (maskPositions w (nonFirstMask a)).length,
      prevAIdx t < (maskPositions w (nonFirstMask a))[t] ∧ w[prevAIdx t] = a ∧
        ∀ k : Fin w.length, prevAIdx t < k →
          k < (maskPositions w (nonFirstMask a))[t] → w[k] ≠ a)
    (j_first : Fin w.length) (hjf_a : w[j_first] = a)
    (hjf_min : ∀ k : Fin w.length, k < j_first → w[k] ≠ a)
    (k : ℕ) (hk : k < (maskPositions w (nonFirstMask a)).length) :
    let pos := maskPositions w (nonFirstMask a)
    let c := h (FreeMonoid.of a)
    let hc : FreeMonoid M →* LocalDivisor c :=
      FreeMonoid.lift fun x : M => ⟨c * x * c, ⟨x * c, by rw [mul_assoc]⟩, ⟨c * x, rfl⟩⟩
    let vM : List M := List.ofFn fun t : Fin pos.length =>
      h (FreeMonoid.ofList ((w.drop ((prevAIdx t).val + 1)).take
        (pos[t].val - ((prevAIdx t).val + 1))))
    (hc (FreeMonoid.ofList (vM.take (k + 1)))).val =
      h (FreeMonoid.ofList ((w.drop j_first.val).take (pos[k].val - j_first.val + 1))) := by
  intro pos c hc vM
  let mask := nonFirstMask a
  have hvMlen : vM.length = pos.length := List.length_ofFn
  induction k with
  | zero =>
    let t0 : Fin pos.length := ⟨0, hk⟩
    have hp0 : prevAIdx t0 = j_first := by
      have hsp := hprevA_spec t0
      by_contra hne
      rcases lt_or_gt_of_ne (fun hv => hne (Fin.ext hv) :
          (prevAIdx t0).val ≠ j_first.val) with hlt | hgt
      · exact hjf_min _ (Fin.lt_def.mpr hlt) hsp.2.1
      · have hmask_p : mask.eval w (prevAIdx t0) :=
          (eval_and w _ _ _).mpr ⟨hsp.2.1,
            (eval_once w _ _).mpr ⟨j_first, Fin.lt_def.mpr hgt, hjf_a⟩⟩
        obtain ⟨u, hu, hget⟩ := List.getElem_of_mem
          ((mem_maskPositions_iff w mask _).mpr hmask_p)
        have hlt_pos : pos[u] < pos[t0] := hget ▸ hsp.1
        have hlt_idx : (⟨u, hu⟩ : Fin pos.length) < t0 :=
          (maskPositions_lt_iff w mask).mp hlt_pos
        exact Nat.not_lt_zero u (Fin.lt_def.mp hlt_idx)
    have htake1 : vM.take 1 = [vM[0]'(by rw [hvMlen]; exact hk)] := by
      rw [List.take_succ_eq_append_getElem (by rw [hvMlen]; exact hk)]; simp
    rw [htake1]
    change (c * (vM[0]'(by rw [hvMlen]; exact hk)) * c) = _
    have hv0 : vM[0]'(by rw [hvMlen]; exact hk) =
        h (FreeMonoid.ofList ((w.drop (j_first.val + 1)).take
          (pos[0].val - (j_first.val + 1)))) := by
      simp [vM, List.getElem_ofFn, hp0, t0]
    rw [hv0]
    have hlt_jf : j_first.val < pos[0].val :=
      Fin.lt_def.mp (hp0 ▸ (hprevA_spec t0).1)
    rw [list_slice_two_a w a j_first pos[0] hlt_jf hjf_a (hpos_isA t0),
      FreeMonoid.ofList_append, FreeMonoid.ofList_append, map_mul, map_mul]
    rfl
  | succ k ihk =>
    have hk0 : k < pos.length := Nat.lt_of_succ_lt hk
    let tk : Fin pos.length := ⟨k, hk0⟩
    let tks : Fin pos.length := ⟨k + 1, hk⟩
    have hlt_ts : pos[tk] < pos[tks] :=
      (maskPositions_lt_iff w mask).mpr (Fin.lt_def.mpr (Nat.lt_succ_self k))
    have hprev_eq : prevAIdx tks = pos[tk] := by
      have hsp := hprevA_spec tks
      by_contra hne
      rcases lt_or_gt_of_ne (fun hv => hne (Fin.ext hv) :
          (prevAIdx tks).val ≠ pos[tk].val) with hlt | hgt
      · exact hsp.2.2 pos[tk] (Fin.lt_def.mpr hlt) hlt_ts (hpos_isA tk)
      · have hmask_p : mask.eval w (prevAIdx tks) :=
          (eval_and w _ _ _).mpr ⟨hsp.2.1,
            (eval_once w _ _).mpr ⟨pos[tk], Fin.lt_def.mpr hgt, hpos_isA tk⟩⟩
        obtain ⟨u, hu, hget⟩ := List.getElem_of_mem
          ((mem_maskPositions_iff w mask _).mpr hmask_p)
        have h1 : tk < (⟨u, hu⟩ : Fin pos.length) :=
          (maskPositions_lt_iff w mask).mp (hget.symm ▸ Fin.lt_def.mpr hgt)
        have h2 : (⟨u, hu⟩ : Fin pos.length) < tks :=
          (maskPositions_lt_iff w mask).mp (hget.symm ▸ hsp.1)
        have h1v := Fin.lt_def.mp h1
        have h2v := Fin.lt_def.mp h2
        dsimp only [tk, tks] at h1v h2v; omega
    have hvlt : k + 1 < vM.length := by rw [hvMlen]; exact hk
    rw [List.take_succ_eq_append_getElem hvlt]
    have hof : FreeMonoid.ofList (vM.take (k + 1) ++ [vM[k + 1]]) =
        FreeMonoid.ofList (vM.take (k + 1)) * FreeMonoid.of vM[k + 1] := by
      rw [FreeMonoid.ofList_append]; rfl
    rw [hof, map_mul]
    have hjf_le : j_first.val ≤ pos[tk].val := by
      by_contra hgt
      exact hjf_min pos[tk] (Fin.lt_def.mpr (by omega)) (hpos_isA tk)
    have hx_end : (hc (FreeMonoid.ofList (vM.take (k + 1)))).val =
        h (FreeMonoid.ofList ((w.drop j_first.val).take (pos[tk].val - j_first.val))) * c := by
      rw [ihk hk0 hvMlen]
      have htake_s : (w.drop j_first.val).take (pos[tk].val - j_first.val + 1) =
          (w.drop j_first.val).take (pos[tk].val - j_first.val) ++ [a] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        congr 1; rw [List.getElem_drop]
        have hadd : j_first.val + (pos[tk].val - j_first.val) = pos[tk].val :=
          Nat.add_sub_cancel' hjf_le
        simp only [List.cons.injEq, and_true, hadd]
        exact hpos_isA tk
      have hpk : pos[k] = pos[tk] := rfl
      rw [hpk, htake_s, FreeMonoid.ofList_append, map_mul]; rfl
    have hy_val : (hc (FreeMonoid.of vM[k + 1])).val = c * (vM[k + 1] * c) := by
      change c * vM[k + 1] * c = _; rw [mul_assoc]
    rw [localDivisor_mul_val _ _ hx_end hy_val]
    have hvget : vM[k + 1] =
        h (FreeMonoid.ofList ((w.drop (pos[tk].val + 1)).take
          (pos[tks].val - (pos[tk].val + 1)))) := by
      simp [vM, List.getElem_ofFn, hprev_eq, tks]
    rw [hvget]
    have hts_lt : pos[tk].val < pos[tks].val := Fin.lt_def.mp hlt_ts
    have hsl := list_slice_three_a w a j_first pos[tk] pos[tks] hjf_le hts_lt
      (hpos_isA tk) (hpos_isA tks)
    have hpos_eq : pos[k + 1] = pos[tks] := rfl
    rw [hpos_eq, hsl, FreeMonoid.ofList_append, FreeMonoid.ofList_append,
      FreeMonoid.ofList_append, map_mul, map_mul, map_mul]
    simp only [c, mul_assoc]; rfl

private noncomputable def assembledPrefixFormula {α M : Type*} [Monoid M] [Fintype M]
    (a : α) (c : M) (m : M) [Fintype (LocalDivisor c)]
    (liftA' sufVal betweenVal : M → PastLTLMod α)
    (relDiv : LocalDivisor c → PastLTLMod α) : PastLTLMod α := by
  classical
  let noA := PastLTLMod.not (PastLTLMod.or (.letter a) (PastLTLMod.once (.letter a)))
  let isFirstA := PastLTLMod.and (.letter a) (PastLTLMod.not (PastLTLMod.once (.letter a)))
  let mask := nonFirstMask a
  let case0 := PastLTLMod.and noA (liftA' m)
  let case1_at := PastLTLMod.and isFirstA
    (PastLTLMod.anyList ((Finset.univ.filter (fun m₀ : M => m₀ * c = m)).toList.map betweenVal))
  let case1_before := PastLTLMod.and (PastLTLMod.not (.letter a)) (PastLTLMod.anyList
    ((Finset.univ.filter (fun p : M × M => p.1 * c * p.2 = m)).toList.map fun p =>
      PastLTLMod.and
        (.since (PastLTLMod.not (.letter a)) (PastLTLMod.and isFirstA (betweenVal p.1)))
        (sufVal p.2)))
  let case2_at := PastLTLMod.and mask (PastLTLMod.anyList
    ((Finset.univ.filter (fun p : M × LocalDivisor c => p.1 * p.2.val = m)).toList.map fun p =>
      PastLTLMod.and (PastLTLMod.once (PastLTLMod.and isFirstA (betweenVal p.1))) (relDiv p.2)))
  let case2_before := PastLTLMod.and (PastLTLMod.not (.letter a)) (PastLTLMod.anyList
    ((Finset.univ.filter (fun p : M × LocalDivisor c × M =>
      p.1 * p.2.1.val * p.2.2 = m)).toList.map fun p =>
      PastLTLMod.and (PastLTLMod.once (PastLTLMod.and isFirstA (betweenVal p.1)))
        (PastLTLMod.and (.since (PastLTLMod.not (.letter a)) (PastLTLMod.and mask (relDiv p.2.1)))
          (sufVal p.2.2))))
  exact PastLTLMod.anyList [case0, case1_at, case1_before, case2_at, case2_before]

private theorem isAllowed_assembledPrefixFormula {α M : Type*} [Monoid M] [Fintype M]
    (allowMod : Bool) (a : α) (c m : M) [Fintype (LocalDivisor c)]
    {liftA' sufVal betweenVal : M → PastLTLMod α} {relDiv : LocalDivisor c → PastLTLMod α}
    (hlift : IsAllowed allowMod (liftA' m)) (hsuf : ∀ x, IsAllowed allowMod (sufVal x))
    (hbet : ∀ x, IsAllowed allowMod (betweenVal x)) (hrel : ∀ y, IsAllowed allowMod (relDiv y)) :
    IsAllowed allowMod (assembledPrefixFormula a c m liftA' sufVal betweenVal relDiv) := by
  classical
  have hlet : IsAllowed allowMod (PastLTLMod.letter a) := by cases allowMod <;> trivial
  have hmask : IsAllowed allowMod (nonFirstMask a) := IsAllowed.and hlet hlet.once
  have hisF : IsAllowed allowMod
      (PastLTLMod.and (.letter a) (PastLTLMod.not (PastLTLMod.once (.letter a)))) :=
    IsAllowed.and hlet hlet.once.not
  have mkSince : ∀ {φ ψ : PastLTLMod α},
      IsAllowed allowMod φ → IsAllowed allowMod ψ → IsAllowed allowMod (.since φ ψ) :=
    fun h1 h2 => by cases allowMod <;> exact ⟨h1, h2⟩
  refine IsAllowed.anyList fun χ hχ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
  rcases hχ with rfl | rfl | rfl | rfl | rfl
  · exact IsAllowed.and (IsAllowed.or hlet hlet.once).not hlift
  · refine IsAllowed.and hisF (IsAllowed.anyList fun ψ hψ => ?_)
    obtain ⟨m₀, _, rfl⟩ := List.mem_map.mp hψ; exact hbet m₀
  · refine IsAllowed.and hlet.not (IsAllowed.anyList fun ψ hψ => ?_)
    obtain ⟨⟨m₀, m₁⟩, _, rfl⟩ := List.mem_map.mp hψ
    exact IsAllowed.and (mkSince hlet.not (IsAllowed.and hisF (hbet m₀))) (hsuf m₁)
  · refine IsAllowed.and hmask (IsAllowed.anyList fun ψ hψ => ?_)
    obtain ⟨⟨m₀, y⟩, _, rfl⟩ := List.mem_map.mp hψ
    exact IsAllowed.and (IsAllowed.and hisF (hbet m₀)).once (hrel y)
  · refine IsAllowed.and hlet.not (IsAllowed.anyList fun ψ hψ => ?_)
    obtain ⟨⟨m₀, y, m₁⟩, _, rfl⟩ := List.mem_map.mp hψ
    exact IsAllowed.and (IsAllowed.and hisF (hbet m₀)).once
      (IsAllowed.and (mkSince hlet.not (IsAllowed.and hmask (hrel y))) (hsuf m₁))

private theorem eval_assembledPrefixFormula {α M : Type*} [Monoid M] [Fintype M]
    (h : FreeMonoid α →* M) (a : α) (m : M) [Fintype (LocalDivisor (h (FreeMonoid.of a)))]
    (liftA' sufVal betweenVal : M → PastLTLMod α)
    (relDiv : LocalDivisor (h (FreeMonoid.of a)) → PastLTLMod α)
    (w : List α) (i : Fin w.length)
    (hlift_i : (∀ j : Fin w.length, j ≤ i → w[j] ≠ a) →
      ((liftA' m).eval w i ↔ h (FreeMonoid.ofList (w.take (i.val + 1))) = m))
    (hsuf_eval : ∀ (k : ℕ), k ≤ i.val →
      (0 < k → ∀ hlt : k - 1 < w.length, w[k - 1] = a) →
      (∀ j : Fin w.length, k ≤ j.val → j ≤ i → w[j] ≠ a) →
      ∀ m' : M, (sufVal m').eval w i ↔
        h (FreeMonoid.ofList ((w.drop k).take (i.val - k + 1))) = m')
    (hbetween_eval : ∀ (k : ℕ) (p : Fin w.length), k ≤ p.val →
      (0 < k → ∀ hlt : k - 1 < w.length, w[k - 1] = a) →
      (∀ j : Fin w.length, k ≤ j.val → j < p → w[j] ≠ a) →
      ∀ m' : M, (betweenVal m').eval w p ↔
        h (FreeMonoid.ofList ((w.drop k).take (p.val - k))) = m')
    (hrelDiv_spec : ∀ (t : Fin (maskPositions w (nonFirstMask a)).length) (j_first : Fin w.length),
      w[j_first] = a → (∀ k : Fin w.length, k < j_first → w[k] ≠ a) →
      ∃ y₀ : LocalDivisor (h (FreeMonoid.of a)),
        y₀.val = h (FreeMonoid.ofList ((w.drop j_first.val).take
          ((maskPositions w (nonFirstMask a))[t].val - j_first.val + 1))) ∧
        ∀ y, (relDiv y).eval w (maskPositions w (nonFirstMask a))[t] ↔ y₀ = y) :
    (assembledPrefixFormula a (h (FreeMonoid.of a)) m liftA' sufVal betweenVal relDiv).eval w i ↔
      h (FreeMonoid.ofList (w.take (i.val + 1))) = m := by
  classical
  let c := h (FreeMonoid.of a)
  let mask := nonFirstMask a
  let pos := maskPositions w mask
  let noA := PastLTLMod.not (PastLTLMod.or (.letter a) (PastLTLMod.once (.letter a)))
  let isFirstA := PastLTLMod.and (.letter a) (PastLTLMod.not (PastLTLMod.once (.letter a)))
  let case0 := PastLTLMod.and noA (liftA' m)
  let case1_at := PastLTLMod.and isFirstA
    (PastLTLMod.anyList ((Finset.univ.filter (fun m₀ : M => m₀ * c = m)).toList.map betweenVal))
  let case1_before := PastLTLMod.and (PastLTLMod.not (.letter a)) (PastLTLMod.anyList
    ((Finset.univ.filter (fun p : M × M => p.1 * c * p.2 = m)).toList.map fun p =>
      PastLTLMod.and
        (.since (PastLTLMod.not (.letter a)) (PastLTLMod.and isFirstA (betweenVal p.1)))
        (sufVal p.2)))
  let case2_at := PastLTLMod.and mask (PastLTLMod.anyList
    ((Finset.univ.filter (fun p : M × LocalDivisor c => p.1 * p.2.val = m)).toList.map fun p =>
      PastLTLMod.and (PastLTLMod.once (PastLTLMod.and isFirstA (betweenVal p.1))) (relDiv p.2)))
  let case2_before := PastLTLMod.and (PastLTLMod.not (.letter a)) (PastLTLMod.anyList
    ((Finset.univ.filter (fun p : M × LocalDivisor c × M =>
      p.1 * p.2.1.val * p.2.2 = m)).toList.map fun p =>
      PastLTLMod.and (PastLTLMod.once (PastLTLMod.and isFirstA (betweenVal p.1)))
        (PastLTLMod.and (.since (PastLTLMod.not (.letter a)) (PastLTLMod.and mask (relDiv p.2.1)))
          (sufVal p.2.2))))
  change (PastLTLMod.anyList [case0, case1_at, case1_before, case2_at, case2_before]).eval w i ↔ _
  simp only [eval_anyList, List.mem_cons, List.not_mem_nil, or_false]
  by_cases hhasA : ∃ j : Fin w.length, j ≤ i ∧ w[j] = a
  · obtain ⟨j₁, hj₁_le, hj₁_a, hj₁_min⟩ := exists_first_letter w a i hhasA
    obtain ⟨j₂, hj₂_le, hj₂_a, hj₂_max⟩ := exists_last_letter w a i hhasA
    have hj₁_le_j₂ : j₁ ≤ j₂ := by
      by_contra hgt; exact hj₁_min j₂ (not_le.mp hgt) hj₂_a
    have hnoA_false : ¬ noA.eval w i := by
      simp only [noA, eval_not, eval_or, PastLTLMod.eval_letter, eval_once, not_not]
      rcases eq_or_lt_of_le hj₁_le with rfl | hlt
      · exact Or.inl hj₁_a
      · exact Or.inr ⟨j₁, hlt, hj₁_a⟩
    have hj₁_isFirst : ∀ k : Fin w.length, k ≤ i → (isFirstA.eval w k ↔ k = j₁) := by
      intro k hki
      simp only [isFirstA, eval_and, eval_not, eval_once, PastLTLMod.eval_letter]
      constructor
      · rintro ⟨hka, hnone⟩
        by_contra hne
        rcases lt_or_gt_of_ne (fun hv => hne (Fin.ext hv) : k.val ≠ j₁.val) with hlt | hgt
        · exact hj₁_min k (Fin.lt_def.mpr hlt) hka
        · exact hnone ⟨j₁, Fin.lt_def.mpr hgt, hj₁_a⟩
      · rintro rfl
        exact ⟨hj₁_a, fun ⟨r, hr, hra⟩ => hj₁_min r hr hra⟩
    have hj₁_bet : ∀ m₀ : M,
        (betweenVal m₀).eval w j₁ ↔ h (FreeMonoid.ofList (w.take j₁.val)) = m₀ := fun m₀ => by
      simpa using hbetween_eval 0 j₁ (Nat.zero_le _) (fun h => (Nat.not_lt_zero _ h).elim)
        (fun j _ hj => hj₁_min j hj) m₀
    by_cases h12 : j₁ = j₂
    · subst h12
      have hmask_false : ∀ k : Fin w.length, k ≤ i → ¬ mask.eval w k := by
        intro k hki hmk
        obtain ⟨hka, honce⟩ := (eval_and w _ _ _).mp hmk
        obtain ⟨r, hrk, hra⟩ := (eval_once w _ _).mp honce
        have hri : r ≤ i := le_of_lt (lt_of_lt_of_le hrk hki)
        have hreq : r = j₁ := by
          by_contra hne
          rcases lt_or_gt_of_ne (fun hv => hne (Fin.ext hv) : r.val ≠ j₁.val) with hlt | hgt
          · exact hj₁_min r (Fin.lt_def.mpr hlt) hra
          · exact hj₂_max r (Fin.lt_def.mpr hgt) hri hra
        have hkeq : k = j₁ := by
          by_contra hne
          rcases lt_or_gt_of_ne (fun hv => hne (Fin.ext hv) : k.val ≠ j₁.val) with hlt | hgt
          · exact hj₁_min k (Fin.lt_def.mpr hlt) hka
          · exact hj₂_max k (Fin.lt_def.mpr hgt) hki hka
        rw [hreq, hkeq] at hrk; exact lt_irrefl _ hrk
      have hc2a_false : ¬ case2_at.eval w i := fun h =>
        hmask_false i le_rfl ((eval_and w _ _ _).mp h).1
      have hc2b_false : ¬ case2_before.eval w i := by
        intro h
        simp only [case2_before, eval_and, eval_anyList, List.mem_map, Finset.mem_toList,
          Finset.mem_filter, Finset.mem_univ, true_and] at h
        obtain ⟨_, _, ⟨⟨m₀, y, m₁⟩, _, rfl⟩, hbody⟩ := h
        simp only [eval_and, PastLTLMod.eval_since] at hbody
        obtain ⟨_, ⟨j, hji, ⟨hjm, _⟩, _⟩, _⟩ := hbody
        exact hmask_false j (le_of_lt hji) hjm
      rcases eq_or_lt_of_le hj₁_le with rfl | hj₁_lt
      · have htake_eq : w.take (j₁.val + 1) = w.take j₁.val ++ [a] := by
          rw [List.take_succ_eq_append_getElem j₁.isLt]
          exact congrArg (w.take j₁.val ++ [·]) hj₁_a
        have hval_eq : h (FreeMonoid.ofList (w.take (j₁.val + 1))) =
            h (FreeMonoid.ofList (w.take j₁.val)) * c := by
          rw [htake_eq, FreeMonoid.ofList_append, map_mul]; rfl
        constructor
        · rintro ⟨χ, (rfl | rfl | rfl | rfl | rfl), hχ⟩
          · exact (hnoA_false ((eval_and w _ _ _).mp hχ).1).elim
          · simp only [case1_at, eval_and, eval_anyList, List.mem_map, Finset.mem_toList,
              Finset.mem_filter, Finset.mem_univ, true_and] at hχ
            obtain ⟨_, _, ⟨m₀, hm₀c, rfl⟩, hbet⟩ := hχ
            rw [hval_eq, (hj₁_bet m₀).mp hbet, hm₀c]
          · exact (((eval_and w _ _ _).mp hχ).1 hj₁_a).elim
          · exact (hc2a_false hχ).elim
          · exact (hc2b_false hχ).elim
        · intro hhm
          refine ⟨case1_at, by simp, ?_⟩
          simp only [case1_at, eval_and, eval_anyList, List.mem_map, Finset.mem_toList,
            Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨(hj₁_isFirst j₁ le_rfl).mpr rfl,
            betweenVal (h (FreeMonoid.ofList (w.take j₁.val))),
            ⟨h (FreeMonoid.ofList (w.take j₁.val)), by rwa [← hval_eq], rfl⟩,
            (hj₁_bet _).mpr rfl⟩
      · have hwa_ne : w[i] ≠ a := hj₂_max i hj₁_lt le_rfl
        have hval_eq : h (FreeMonoid.ofList (w.take (i.val + 1))) =
            h (FreeMonoid.ofList (w.take j₁.val)) * c *
              h (FreeMonoid.ofList ((w.drop (j₁.val + 1)).take (i.val - (j₁.val + 1) + 1))) := by
          have hsp : w.take (i.val + 1) = w.take j₁.val ++ [a] ++
              (w.drop (j₁.val + 1)).take (i.val - (j₁.val + 1) + 1) := by
            have hdrop : (w.drop j₁.val).take (i.val - j₁.val + 1) =
                [a] ++ (w.drop (j₁.val + 1)).take (i.val - (j₁.val + 1) + 1) := by
              refine List.ext_getElem (by simp [List.length_take]; omega) fun k hk1 hk2 => ?_
              simp only [List.length_take, List.length_drop, lt_inf_iff] at hk1
              rw [List.getElem_take, List.getElem_drop]
              cases k with
              | zero =>
                simp only [add_zero, List.cons_append, List.getElem_cons_zero]; exact hj₁_a
              | succ k' =>
                rw [List.getElem_append_right (by simp), List.getElem_take, List.getElem_drop]
                congr 1; simp; omega
            rw [take_succ_split w i j₁.val (le_of_lt (Fin.lt_def.mp hj₁_lt)), hdrop,
              List.append_assoc]
          rw [hsp, FreeMonoid.ofList_append, FreeMonoid.ofList_append, map_mul, map_mul]; rfl
        have hsuf_i : ∀ m₁, (sufVal m₁).eval w i ↔
            h (FreeMonoid.ofList ((w.drop (j₁.val + 1)).take (i.val - (j₁.val + 1) + 1))) = m₁ :=
          fun m₁ => hsuf_eval (j₁.val + 1) (by have := Fin.lt_def.mp hj₁_lt; omega)
            (fun _ _ => by simpa using hj₁_a)
            (fun j hj1 hj2 => hj₂_max j (Fin.lt_def.mpr (by omega)) hj2) m₁
        constructor
        · rintro ⟨χ, (rfl | rfl | rfl | rfl | rfl), hχ⟩
          · exact (hnoA_false ((eval_and w _ _ _).mp hχ).1).elim
          · exact (hwa_ne ((eval_and w _ _ _).mp ((eval_and w _ _ _).mp hχ).1).1).elim
          · simp only [case1_before, eval_and, eval_not, eval_anyList, List.mem_map,
              Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
              exists_exists_and_eq_and, PastLTLMod.eval_letter, PastLTLMod.eval_since] at hχ
            obtain ⟨_, ⟨m₀, m₁⟩, hprod, ⟨j, hji, ⟨hjF, hjb⟩, _⟩, hsuf⟩ := hχ
            have hjeq : j = j₁ := (hj₁_isFirst j (le_of_lt hji)).mp hjF
            subst hjeq
            rw [hval_eq, (hj₁_bet m₀).mp hjb, (hsuf_i m₁).mp hsuf, hprod]
          · exact (hc2a_false hχ).elim
          · exact (hc2b_false hχ).elim
        · intro hhm
          refine ⟨case1_before, by simp, ?_⟩
          simp only [case1_before, eval_and, eval_not, eval_anyList, List.mem_map,
            Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
            exists_exists_and_eq_and, PastLTLMod.eval_letter, PastLTLMod.eval_since]
          let m₀ := h (FreeMonoid.ofList (w.take j₁.val))
          let m₁ := h (FreeMonoid.ofList ((w.drop (j₁.val + 1)).take (i.val - (j₁.val + 1) + 1)))
          exact ⟨hwa_ne, (m₀, m₁), by rwa [← hval_eq],
            ⟨j₁, hj₁_lt, ⟨(hj₁_isFirst j₁ (le_of_lt hj₁_lt)).mpr rfl, (hj₁_bet m₀).mpr rfl⟩,
              fun k hjk hki => hj₂_max k hjk (le_of_lt hki)⟩,
            (hsuf_i m₁).mpr rfl⟩
    · have hj₁_lt_j₂ : j₁ < j₂ := lt_of_le_of_ne hj₁_le_j₂ h12
      have hj₂_mask : mask.eval w j₂ :=
        (eval_and w _ _ _).mpr ⟨hj₂_a, (eval_once w _ _).mpr ⟨j₁, hj₁_lt_j₂, hj₁_a⟩⟩
      obtain ⟨t₂, ht₂_lt, ht₂_get⟩ := List.getElem_of_mem
        ((mem_maskPositions_iff w mask j₂).mpr hj₂_mask)
      let t₂' : Fin pos.length := ⟨t₂, ht₂_lt⟩
      have ht₂_eq : pos[t₂'] = j₂ := ht₂_get
      obtain ⟨y₀, hy₀_val, hy₀_spec⟩ := hrelDiv_spec t₂' j₁ hj₁_a hj₁_min
      rw [ht₂_eq] at hy₀_val hy₀_spec
      have hc1a_false : ¬ case1_at.eval w i := by
        intro h
        simp only [case1_at, isFirstA, eval_and, eval_not, eval_once, PastLTLMod.eval_letter] at h
        exact h.1.2 ⟨j₁, lt_of_lt_of_le hj₁_lt_j₂ hj₂_le, hj₁_a⟩
      have hc1b_false : ¬ case1_before.eval w i := by
        intro h
        simp only [case1_before, eval_and, eval_not, eval_anyList, List.mem_map,
          Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
          exists_exists_and_eq_and, PastLTLMod.eval_letter, PastLTLMod.eval_since] at h
        obtain ⟨hwa, _, _, ⟨j, hji, ⟨hjF, _⟩, hall⟩, _⟩ := h
        have hjeq : j = j₁ := (hj₁_isFirst j (le_of_lt hji)).mp hjF
        subst hjeq
        have hj₂_lt : j₂ < i := lt_of_le_of_ne hj₂_le fun heq => hwa (heq ▸ hj₂_a)
        exact hall j₂ hj₁_lt_j₂ hj₂_lt hj₂_a
      rcases eq_or_lt_of_le hj₂_le with rfl | hj₂_lt
      · have hval_eq : h (FreeMonoid.ofList (w.take (j₂.val + 1))) =
            h (FreeMonoid.ofList (w.take j₁.val)) * y₀.val := by
          rw [hy₀_val, ← map_mul, ← FreeMonoid.ofList_append,
            ← take_succ_split w j₂ j₁.val (le_of_lt (Fin.lt_def.mp hj₁_lt_j₂))]
        constructor
        · rintro ⟨χ, (rfl | rfl | rfl | rfl | rfl), hχ⟩
          · exact (hnoA_false ((eval_and w _ _ _).mp hχ).1).elim
          · exact (hc1a_false hχ).elim
          · exact (hc1b_false hχ).elim
          · simp only [case2_at, eval_and, eval_anyList, List.mem_map, Finset.mem_toList,
              Finset.mem_filter, Finset.mem_univ, true_and, exists_exists_and_eq_and,
              eval_once] at hχ
            obtain ⟨_, ⟨m₀, y⟩, hprod, ⟨j, hjlt, hjF, hjb⟩, hrel⟩ := hχ
            have hjeq : j = j₁ := (hj₁_isFirst j (le_of_lt hjlt)).mp hjF
            subst hjeq
            rw [hval_eq, (hj₁_bet m₀).mp hjb, (hy₀_spec y).mp hrel, hprod]
          · exact (((eval_and w _ _ _).mp hχ).1 hj₂_a).elim
        · intro hhm
          refine ⟨case2_at, by simp, ?_⟩
          simp only [case2_at, eval_and, eval_anyList, List.mem_map, Finset.mem_toList,
            Finset.mem_filter, Finset.mem_univ, true_and, exists_exists_and_eq_and, eval_once]
          let m₀ := h (FreeMonoid.ofList (w.take j₁.val))
          exact ⟨hj₂_mask, (m₀, y₀), by rwa [← hval_eq],
            ⟨j₁, hj₁_lt_j₂, (hj₁_isFirst j₁ (le_of_lt hj₁_lt_j₂)).mpr rfl, (hj₁_bet m₀).mpr rfl⟩,
            (hy₀_spec y₀).mpr rfl⟩
      · have hwa_ne : w[i] ≠ a := hj₂_max i hj₂_lt le_rfl
        have hval_eq : h (FreeMonoid.ofList (w.take (i.val + 1))) =
            h (FreeMonoid.ofList (w.take j₁.val)) * y₀.val *
              h (FreeMonoid.ofList ((w.drop (j₂.val + 1)).take (i.val - (j₂.val + 1) + 1))) := by
          rw [hy₀_val]
          have hsp : w.take (i.val + 1) = w.take j₁.val ++
              (w.drop j₁.val).take (j₂.val - j₁.val + 1) ++
              (w.drop (j₂.val + 1)).take (i.val - (j₂.val + 1) + 1) := by
            refine List.ext_getElem (by simp [List.length_take]; omega) fun k hk1 hk2 => ?_
            simp only [List.length_take, lt_inf_iff] at hk1
            rw [List.getElem_take]
            by_cases h1 : k < j₁.val
            · rw [List.getElem_append_left (by simp [List.length_take]; omega),
                List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
            · by_cases h2 : k ≤ j₂.val
              · rw [List.getElem_append_left (by simp [List.length_take]; omega),
                  List.getElem_append_right (by simp [List.length_take]; omega),
                  List.getElem_take, List.getElem_drop]
                congr 1; simp [List.length_take]; omega
              · rw [List.getElem_append_right (by simp [List.length_take]; omega),
                  List.getElem_take, List.getElem_drop]
                congr 1; simp [List.length_take]; omega
          rw [hsp, FreeMonoid.ofList_append, FreeMonoid.ofList_append, map_mul, map_mul]
        have hsuf_i : ∀ m₁, (sufVal m₁).eval w i ↔
            h (FreeMonoid.ofList ((w.drop (j₂.val + 1)).take (i.val - (j₂.val + 1) + 1))) = m₁ :=
          fun m₁ => hsuf_eval (j₂.val + 1) (by have := Fin.lt_def.mp hj₂_lt; omega)
            (fun _ _ => by simpa using hj₂_a)
            (fun j hj1 hj2 => hj₂_max j (Fin.lt_def.mpr (by omega)) hj2) m₁
        constructor
        · rintro ⟨χ, (rfl | rfl | rfl | rfl | rfl), hχ⟩
          · exact (hnoA_false ((eval_and w _ _ _).mp hχ).1).elim
          · exact (hc1a_false hχ).elim
          · exact (hc1b_false hχ).elim
          · exact (hwa_ne ((eval_and w _ _ _).mp ((eval_and w _ _ _).mp hχ).1).1).elim
          · simp only [case2_before, eval_and, eval_not, eval_anyList, List.mem_map,
              Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
              exists_exists_and_eq_and, eval_once, PastLTLMod.eval_letter,
              PastLTLMod.eval_since] at hχ
            obtain ⟨_, ⟨m₀, y, m₁⟩, hprod,
              ⟨j', hj'lt, hj'F, hj'b⟩, ⟨j, hji, ⟨hjm, hjrel⟩, hall⟩, hsuf⟩ := hχ
            have hj'eq : j' = j₁ := (hj₁_isFirst j' (le_of_lt hj'lt)).mp hj'F
            subst hj'eq
            have hjeq : j = j₂ := by
              by_contra hne
              rcases lt_or_gt_of_ne (fun hv => hne (Fin.ext hv) : j.val ≠ j₂.val) with hlt | hgt
              · exact hall j₂ (Fin.lt_def.mpr hlt) hj₂_lt hj₂_a
              · exact hj₂_max j (Fin.lt_def.mpr hgt) (le_of_lt hji) ((eval_and w _ _ _).mp hjm).1
            subst hjeq
            rw [hval_eq, (hj₁_bet m₀).mp hj'b, (hy₀_spec y).mp hjrel, (hsuf_i m₁).mp hsuf, hprod]
        · intro hhm
          refine ⟨case2_before, by simp, ?_⟩
          simp only [case2_before, eval_and, eval_not, eval_anyList, List.mem_map,
            Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
            exists_exists_and_eq_and, eval_once, PastLTLMod.eval_letter, PastLTLMod.eval_since]
          let m₀ := h (FreeMonoid.ofList (w.take j₁.val))
          let m₁ := h (FreeMonoid.ofList ((w.drop (j₂.val + 1)).take (i.val - (j₂.val + 1) + 1)))
          exact ⟨hwa_ne, (m₀, y₀, m₁), by rwa [← hval_eq],
            ⟨j₁, lt_trans hj₁_lt_j₂ hj₂_lt,
              (hj₁_isFirst j₁ (le_of_lt (lt_trans hj₁_lt_j₂ hj₂_lt))).mpr rfl,
              (hj₁_bet m₀).mpr rfl⟩,
            ⟨j₂, hj₂_lt, ⟨hj₂_mask, (hy₀_spec y₀).mpr rfl⟩,
              fun k hjk hki => hj₂_max k hjk (le_of_lt hki)⟩,
            (hsuf_i m₁).mpr rfl⟩
  · have hnoa : ∀ j : Fin w.length, j ≤ i → w[j] ≠ a := fun j hji hja => hhasA ⟨j, hji, hja⟩
    have hnoA_true : noA.eval w i := by
      simp only [noA, eval_not, eval_or, PastLTLMod.eval_letter, eval_once, not_or, not_exists]
      exact ⟨hnoa i le_rfl, fun j ⟨hji, hja⟩ => hnoa j (le_of_lt hji) hja⟩
    constructor
    · rintro ⟨χ, (rfl | rfl | rfl | rfl | rfl), hχ⟩
      · exact (hlift_i hnoa).mp ((eval_and w _ _ _).mp hχ).2
      · exact (hnoa i le_rfl ((eval_and w _ _ _).mp ((eval_and w _ _ _).mp hχ).1).1).elim
      · simp only [case1_before, isFirstA, eval_and, eval_not, eval_anyList, List.mem_map,
          Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
          exists_exists_and_eq_and, PastLTLMod.eval_letter, PastLTLMod.eval_since] at hχ
        obtain ⟨_, _, _, ⟨j, hji, ⟨⟨hja, _⟩, _⟩, _⟩, _⟩ := hχ
        exact (hnoa j (le_of_lt hji) hja).elim
      · exact (hnoa i le_rfl ((eval_and w _ _ _).mp ((eval_and w _ _ _).mp hχ).1).1).elim
      · simp only [case2_before, isFirstA, eval_and, eval_not, eval_anyList, List.mem_map,
          Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
          exists_exists_and_eq_and, eval_once, PastLTLMod.eval_letter,
          PastLTLMod.eval_since] at hχ
        obtain ⟨_, _, _, ⟨j, hji, ⟨hja, _⟩, _⟩, _⟩ := hχ
        exact (hnoa j (le_of_lt hji) hja).elim
    · intro hhm
      exact ⟨case0, by simp, (eval_and w _ _ _).mpr ⟨hnoA_true, (hlift_i hnoa).mpr hhm⟩⟩

/-- **Diekert–Kufleitner Local Divisor Theorem** (unified for aperiodic and solvable-group finite
monoids): every prefix evaluation `h(w[0..i]) = m` is definable in `IsAllowed allowMod`. -/
private theorem monoid_prefix_pastLTL.{u} (allowMod : Bool) :
    ∀ (cardM : ℕ) (cardA : ℕ) {α M : Type u} [Fintype α] [Monoid M] [Fintype M],
      Fintype.card M = cardM → Fintype.card α = cardA →
      MonoidOk allowMod M →
      ∀ (h : FreeMonoid α →* M) (m : M),
        ∃ φ : PastLTLMod α, IsAllowed allowMod φ ∧
          ∀ (w : List α) (i : Fin w.length),
            φ.eval w i ↔ h (FreeMonoid.ofList (w.take (i.val + 1))) = m := by
  intro cardM
  induction cardM using Nat.strong_induction_on with
  | ind cardM ihM =>
    intro cardA
    induction cardA using Nat.strong_induction_on with
    | ind cardA ihA =>
      intro α M _ _ _ hcardM hcardA hM h m
      classical
      by_cases hallU : ∀ a : α, IsUnit (h (FreeMonoid.of a))
      · exact all_units_prefix hM h hallU m
      · push Not at hallU
        obtain ⟨a, ha_nu⟩ := hallU
        let c : M := h (FreeMonoid.of a)
        -- Inner IH on alphabet `α' = { b : α // b ≠ a }`.
        let α' := { b : α // b ≠ a }
        have hcardA' : Fintype.card α' < cardA := by
          rw [← hcardA]
          have hsub : (Finset.univ.map (Function.Embedding.subtype (· ≠ a))) ⊂ Finset.univ := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.subset_univ _, fun heq => ?_⟩
            have ha_in : a ∈ Finset.univ.map (Function.Embedding.subtype (· ≠ a)) :=
              heq ▸ Finset.mem_univ a
            obtain ⟨⟨b, hba⟩, _, hba_eq⟩ := Finset.mem_map.mp ha_in
            exact hba hba_eq
          have hlt := Finset.card_lt_card hsub
          rw [Finset.card_map] at hlt
          exact hlt
        let h' : FreeMonoid α' →* M := h.comp (FreeMonoid.map Subtype.val)
        have hIH_A : ∀ m' : M, ∃ φ : PastLTLMod α', IsAllowed allowMod φ ∧
            ∀ (w' : List α') (i : Fin w'.length),
              φ.eval w' i ↔ h' (FreeMonoid.ofList (w'.take (i.val + 1))) = m' :=
          fun m' => ihA (Fintype.card α') hcardA' hcardM rfl hM h' m'
        choose φA' hφA'_ok hφA'_eval using hIH_A
        -- Lift `φA' m'` to `PastLTLMod α` via `.letter b' ↦ .letter b'.1`.
        let liftA' (m' : M) : PastLTLMod α := subst (fun b' : α' => .letter b'.1) (φA' m')
        have hliftA'_ok : ∀ m', IsAllowed allowMod (liftA' m') := fun m' =>
          isAllowed_subst (fun _ => by cases allowMod <;> trivial) (hφA'_ok m')
        have hliftA'_eval : ∀ (m' : M) (u : List α) (i : Fin u.length),
            (∀ j : Fin u.length, u[j] ≠ a) →
            ((liftA' m').eval u i ↔ h (FreeMonoid.ofList (u.take (i.val + 1))) = m') := by
          intro m' u i hnoa
          let u' : List α' := List.ofFn fun j : Fin u.length => ⟨u[j], hnoa j⟩
          have hu'len : u'.length = u.length := List.length_ofFn
          have hmatch : ∀ (b' : α') (j : Fin u.length),
              (PastLTLMod.letter b'.1).eval u j ↔ u'[Fin.cast hu'len.symm j] = b' := by
            intro b' j
            rw [show u'[Fin.cast hu'len.symm j] = ⟨u[j], hnoa j⟩ from by
              simp [u', List.getElem_ofFn]]
            simp only [PastLTLMod.eval_letter]
            exact ⟨fun heq => Subtype.ext heq, fun heq => congrArg Subtype.val heq⟩
          rw [eval_subst _ u u' hu'len hmatch, hφA'_eval]
          simp only [Fin.val_cast]
          have hmap : (u'.take (i.val + 1)).map Subtype.val = u.take (i.val + 1) := by
            refine List.ext_getElem (by simp [hu'len]) fun k hk1 hk2 => ?_
            simp [u', List.getElem_take, List.getElem_ofFn]
          have hfree : FreeMonoid.map Subtype.val (FreeMonoid.ofList (u'.take (i.val + 1))) =
              FreeMonoid.ofList (u.take (i.val + 1)) := by
            rw [freeMonoid_map_ofList, hmap]
          simp only [h', MonoidHom.comp_apply, hfree]
        -- Outer IH on `LocalDivisor c` with alphabet `M`.
        have := Fintype.ofFinite (LocalDivisor c)
        have hcardMc : Fintype.card (LocalDivisor c) < cardM :=
          hcardM ▸ card_localDivisor_lt c ha_nu
        have hMc_ok : MonoidOk allowMod (LocalDivisor c) := monoidOk_localDivisor c hM
        let hc : FreeMonoid M →* LocalDivisor c :=
          FreeMonoid.lift fun x : M => ⟨c * x * c, ⟨x * c, by rw [mul_assoc]⟩, ⟨c * x, rfl⟩⟩
        have hIH_M : ∀ y : LocalDivisor c, ∃ θ : PastLTLMod M, IsAllowed allowMod θ ∧
            ∀ (v : List M) (t : Fin v.length),
              θ.eval v t ↔ hc (FreeMonoid.ofList (v.take (t.val + 1))) = y :=
          fun y => ihM (Fintype.card (LocalDivisor c)) hcardMc (Fintype.card M) rfl rfl hMc_ok hc y
        choose θM hθM_ok hθM_eval using hIH_M
        -- Relativized suffix formula `sufVal m'` checks `h(factor after last a up to i) = m'`
        -- at any position `i` with `w[i] ≠ a`.
        let sufVal (m' : M) : PastLTLMod α := relAfterStop (.letter a) (liftA' m')
        have hsufVal_ok : ∀ m', IsAllowed allowMod (sufVal m') := fun m' =>
          isAllowed_relAfterStop (by cases allowMod <;> trivial) (hliftA'_ok m')
        -- `betweenVal m'` checks the `a`-free factor strictly between previous `a` and `i`.
        let betweenVal (m' : M) : PastLTLMod α :=
          if m' = 1 then
            PastLTLMod.or (PastLTLMod.not (.prev PastLTLMod.top))
              (PastLTLMod.or (.prev (.letter a))
                (.prev (PastLTLMod.and (PastLTLMod.not (.letter a)) (sufVal 1))))
          else .prev (PastLTLMod.and (PastLTLMod.not (.letter a)) (sufVal m'))
        have hbetween_ok : ∀ m', IsAllowed allowMod (betweenVal m') := fun m' => by
          dsimp only [betweenVal]
          have hna : IsAllowed allowMod (PastLTLMod.not (.letter a)) :=
            IsAllowed.not (by cases allowMod <;> trivial)
          have h1 : IsAllowed allowMod
              (.prev (PastLTLMod.and (PastLTLMod.not (.letter a)) (sufVal m'))) := by
            have := IsAllowed.and hna (hsufVal_ok m')
            cases allowMod <;> exact this
          split_ifs with hm1
          · refine IsAllowed.or (IsAllowed.not (by cases allowMod <;> exact IsAllowed.top _))
              (IsAllowed.or (by cases allowMod <;> trivial) ?_)
            have := IsAllowed.and hna (hsufVal_ok 1)
            cases allowMod <;> exact this
          · exact h1
        -- Helper lemma: evaluating `sufVal m'` on an `a`-free block starting at `k`.
        have hsuf_eval : ∀ (w : List α) (k : ℕ) (i : Fin w.length) (hki : k ≤ i.val)
            (hprev : ∀ hk : 0 < k, ∀ hlt : k - 1 < w.length, w[k - 1] = a)
            (hnoa : ∀ j : Fin w.length, k ≤ j.val → j ≤ i → w[j] ≠ a) (m' : M),
            (sufVal m').eval w i ↔
              h (FreeMonoid.ofList ((w.drop k).take (i.val - k + 1))) = m' := by
          intro w k i hki hprev hnoa m'
          have h1 := eval_relAfterStop (.letter a) w k hprev (liftA' m') i hki
            (fun j hkj hji => hnoa j hkj (le_of_lt hji)) (hliftA'_ok m').isPureModPast
          rw [h1]
          have hlt_drop : i.val - k < (w.drop k).length := by simp; omega
          let u := (w.drop k).take (i.val - k + 1)
          have hulen : u.length = i.val - k + 1 := by
            simp [u, List.length_take]; omega
          have hult : i.val - k < u.length := by rw [hulen]; omega
          have hlast : (liftA' m').eval (w.drop k) ⟨i.val - k, hlt_drop⟩ ↔
              (liftA' m').eval u ⟨i.val - k, hult⟩ :=
            (pastLTL_eval_take (liftA' m') (w.drop k) (i.val - k) hlt_drop ⟨i.val - k, hult⟩).symm
          rw [hlast, hliftA'_eval m' u ⟨i.val - k, hult⟩]
          · have hutake : u.take (i.val - k + 1) = u := List.take_of_length_le (by omega)
            rw [hutake]
          · intro j
            have hjlt : j.val < i.val - k + 1 := by rw [← hulen]; exact j.isLt
            have hkjle : k + j.val ≤ i.val := by omega
            have hkjlt : k + j.val < w.length := lt_of_le_of_lt hkjle i.isLt
            have hget : u[j] = w[k + j.val]'hkjlt := by
              simp [u, List.getElem_take, List.getElem_drop]
            rw [hget]
            exact hnoa ⟨k + j.val, hkjlt⟩ (Nat.le_add_right k j.val) (Fin.le_def.mpr hkjle)
        -- Helper lemma: evaluating `betweenVal m'` at an index `i` where `k ≤ i` is the start
        -- of the `a`-free block immediately preceding `i` (so `k = i` if `i = 0` or `w[i-1] = a`).
        have hbetween_eval : ∀ (w : List α) (k : ℕ) (i : Fin w.length) (hki : k ≤ i.val)
            (hprev : ∀ hk : 0 < k, ∀ hlt : k - 1 < w.length, w[k - 1] = a)
            (hnoa : ∀ j : Fin w.length, k ≤ j.val → j < i → w[j] ≠ a) (m' : M),
            (betweenVal m').eval w i ↔
              h (FreeMonoid.ofList ((w.drop k).take (i.val - k))) = m' := by
          intro w k i hki hprev hnoa m'
          by_cases hkeq : k = i.val
          · have htake0 : (w.drop k).take (i.val - k) = [] := by rw [hkeq]; simp
            rw [htake0]
            simp only [FreeMonoid.ofList_nil, map_one, betweenVal]
            by_cases hm1 : m' = 1
            · subst hm1
              simp only [↓reduceIte, eval_or, eval_not, PastLTLMod.eval_prev,
                PastLTLMod.eval_letter, eval_top, eval_and, iff_true]
              by_cases hk0 : k = 0
              · left; rintro ⟨hpos, _⟩; omega
              · right; left
                refine ⟨by omega, ?_⟩
                have hpk := hprev (by omega) (by have := i.isLt; omega)
                simpa [hkeq] using hpk
            · simp only [hm1, ↓reduceIte, PastLTLMod.eval_prev, PastLTLMod.eval_letter,
                eval_and, eval_not]
              constructor
              · rintro ⟨hipos, hna, _⟩
                have hpk := hprev (by omega) (by have := i.isLt; omega)
                exact (hna (by simpa [hkeq] using hpk)).elim
              · intro h1; exact (hm1 h1.symm).elim
          · have hlt : k < i.val := by omega
            have hipos : 0 < i.val := by omega
            let ip : Fin w.length := ⟨i.val - 1, by omega⟩
            have hip_noa : w[ip] ≠ a :=
              hnoa ip (by dsimp only [ip]; omega) (Fin.lt_def.mpr (by dsimp only [ip]; omega))
            have hsuf_ip := hsuf_eval w k ip (by dsimp only [ip]; omega) hprev
              (fun j hkj hjle => hnoa j hkj
                (Fin.lt_def.mpr (by have := Fin.le_def.mp hjle; dsimp only [ip] at this; omega)))
            have hidx_eq : ip.val - k + 1 = i.val - k := by dsimp only [ip]; omega
            dsimp only [betweenVal]
            split_ifs with hm1
            · subst hm1
              simp only [eval_or, eval_not, PastLTLMod.eval_prev, PastLTLMod.eval_letter, eval_top,
                exists_const, eval_and, hipos, not_true_eq_false, false_or, exists_true_left]
              have hne_i : ¬ w[(⟨i.val - 1, by omega⟩ : Fin w.length)] = a := hip_noa
              simp only [hne_i, false_or, not_false_eq_true, true_and]
              have h1 := hsuf_ip 1
              rw [hidx_eq] at h1
              exact h1
            · simp only [PastLTLMod.eval_prev, PastLTLMod.eval_letter, eval_and, eval_not, hipos,
                exists_true_left]
              have hne_i : ¬ w[(⟨i.val - 1, by omega⟩ : Fin w.length)] = a := hip_noa
              simp only [hne_i, not_false_eq_true, true_and]
              have h1 := hsuf_ip m'
              rw [hidx_eq] at h1
              exact h1
        let mask : PastLTLMod α := nonFirstMask a
        let relDiv (y : LocalDivisor c) : PastLTLMod α := relAt mask betweenVal (θM y)
        have hlet_ok : IsAllowed allowMod (PastLTLMod.letter a) := by cases allowMod <;> trivial
        have hmask_ok : IsAllowed allowMod mask := IsAllowed.and hlet_ok hlet_ok.once
        have hrelDiv_ok : ∀ y, IsAllowed allowMod (relDiv y) := fun y =>
          isAllowed_relAt hmask_ok hbetween_ok (hθM_ok y)
        refine ⟨assembledPrefixFormula a c m liftA' sufVal betweenVal relDiv,
          isAllowed_assembledPrefixFormula allowMod a c m (hliftA'_ok m) hsufVal_ok hbetween_ok
            hrelDiv_ok,
          fun w i => ?_⟩
        let pos := maskPositions w mask
        have hpos_isA : ∀ t : Fin pos.length, w[pos[t]] = a := fun t =>
          ((eval_and w _ _ _).mp ((mem_maskPositions_iff w mask _).mp (List.getElem_mem t.isLt))).1
        have hpos_hasPrevA : ∀ t : Fin pos.length, ∃ j : Fin w.length, j < pos[t] ∧ w[j] = a :=
          fun t => (eval_once w _ _).mp
            ((eval_and w _ _ _).mp
              ((mem_maskPositions_iff w mask _).mp (List.getElem_mem t.isLt))).2
        have hex_prevA : ∀ p : Fin w.length, (∃ j : Fin w.length, j < p ∧ w[j] = a) →
            ∃ j₀ : Fin w.length, j₀ < p ∧ w[j₀] = a ∧
              ∀ k : Fin w.length, j₀ < k → k < p → w[k] ≠ a := by
          intro p hp
          let S := Finset.univ.filter (fun j : Fin w.length => j < p ∧ w[j] = a)
          have hSne : S.Nonempty := by
            obtain ⟨j, hjp, hja⟩ := hp
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjp, hja⟩⟩
          let j₀ := S.max' hSne
          have hj₀ := Finset.mem_filter.mp (Finset.max'_mem S hSne)
          refine ⟨j₀, hj₀.2.1, hj₀.2.2, fun k hjk hkp hka => ?_⟩
          exact not_le_of_gt hjk
            (Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkp, hka⟩))
        let prevAIdx (t : Fin pos.length) : Fin w.length :=
          (hex_prevA pos[t] (hpos_hasPrevA t)).choose
        have hprevA_spec (t : Fin pos.length) :
            prevAIdx t < pos[t] ∧ w[prevAIdx t] = a ∧
              ∀ k : Fin w.length, prevAIdx t < k → k < pos[t] → w[k] ≠ a :=
          (hex_prevA pos[t] (hpos_hasPrevA t)).choose_spec
        let vM : List M := List.ofFn fun t : Fin pos.length =>
          h (FreeMonoid.ofList ((w.drop ((prevAIdx t).val + 1)).take
            (pos[t].val - ((prevAIdx t).val + 1))))
        have hvMlen : vM.length = pos.length := List.length_ofFn
        have hvM_match : ∀ (m' : M) (t : Fin vM.length),
            (betweenVal m').eval w pos[Fin.cast hvMlen t] ↔ vM[t] = m' := by
          intro m' t
          let t' : Fin pos.length := Fin.cast hvMlen t
          have hsp := hprevA_spec t'
          have h1 := hbetween_eval w ((prevAIdx t').val + 1) pos[t']
            (by have := Fin.lt_def.mp hsp.1; omega)
            (fun _ _ => by simpa using hsp.2.1)
            (fun j hj1 hj2 => hsp.2.2 j (Fin.lt_def.mpr (by omega)) hj2) m'
          rw [h1]
          have hvget : vM[t] = h (FreeMonoid.ofList ((w.drop ((prevAIdx t').val + 1)).take
              (pos[t'].val - ((prevAIdx t').val + 1)))) := by
            have hteq : (⟨t.val, by rw [← hvMlen]; exact t.isLt⟩ : Fin pos.length) = t' :=
              Fin.ext rfl
            simp [vM, List.getElem_ofFn, hteq, t']
          rw [hvget]
        refine eval_assembledPrefixFormula h a m liftA' sufVal betweenVal relDiv w i
          (fun hnoa => ?_) (fun k hki => hsuf_eval w k i hki)
          (fun k p hkp => hbetween_eval w k p hkp) (fun t j_first hjf_a hjf_min => ?_)
        · have h1 := hsuf_eval w 0 i (Nat.zero_le _) (fun h => (Nat.not_lt_zero _ h).elim)
            (fun j _ hji => hnoa j hji) m
          have hpref := eval_relAfterStop (.letter a) w 0 (fun h => (Nat.not_lt_zero _ h).elim)
            (liftA' m) i (Nat.zero_le _) (fun j _ hji => hnoa j (le_of_lt hji))
            (hliftA'_ok m).isPureModPast
          have h0 : (liftA' m).eval w i ↔ (liftA' m).eval (w.drop 0) ⟨i.val - 0, by simp⟩ := by
            simp only [Nat.sub_zero]; rfl
          simpa [sufVal, List.drop_zero] using h0.trans (hpref.symm.trans h1)
        · refine ⟨hc (FreeMonoid.ofList (vM.take (t.val + 1))),
            localDivisor_telescoping h a w prevAIdx hpos_isA hprevA_spec
              j_first hjf_a hjf_min t.val t.isLt, fun y => ?_⟩
          let t' : Fin vM.length := Fin.cast hvMlen.symm t
          have hcast : Fin.cast hvMlen t' = t := Fin.ext rfl
          rw [← hcast]
          exact (eval_relAt mask betweenVal w vM hvMlen hvM_match (θM y)
            (hθM_ok y).isPureModPast t').trans (hθM_eval y vM t')

/-! ### Public algebraic-to-temporal theorems -/

private theorem monoid_prefix_pastLTL_poly.{u, v} (allowMod : Bool)
    {α : Type u} {M : Type v} [Finite α] [Monoid M] [Finite M]
    (hM : MonoidOk allowMod M) (h : FreeMonoid α →* M) (m : M) :
    ∃ φ : PastLTLMod α, IsAllowed allowMod φ ∧
      ∀ (w : List α) (i : Fin w.length),
        φ.eval w i ↔ h (FreeMonoid.ofList (w.take (i.val + 1))) = m := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite M
  let α' := ULift.{v} α
  let M' := ULift.{u} M
  let eUp : M →* M' := { toFun := ULift.up, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hsurj : Function.Surjective eUp := fun ⟨x⟩ => ⟨x, rfl⟩
  have hM' : MonoidOk allowMod M' := by
    cases allowMod with
    | false => exact isAperiodicMonoid_of_surjective_hom eUp hsurj hM
    | true => exact everySubgroupSolvable_of_surjective_hom eUp hsurj hM
  let h' : FreeMonoid α' →* M' :=
    FreeMonoid.lift fun a => ULift.up (h (FreeMonoid.of a.down))
  have hh'_eq : ∀ u : List α,
      h' (FreeMonoid.ofList (u.map ULift.up)) = ULift.up (h (FreeMonoid.ofList u)) := by
    intro u
    induction u with
    | nil => simp only [List.map_nil, FreeMonoid.ofList_nil, map_one]; rfl
    | cons a t ih =>
      change h' (FreeMonoid.of (ULift.up a) * FreeMonoid.ofList (t.map ULift.up)) =
        ULift.up (h (FreeMonoid.of a * FreeMonoid.ofList t))
      rw [map_mul, map_mul, ih]; rfl
  obtain ⟨φ', hφ'_ok, hφ'_eval⟩ :=
    monoid_prefix_pastLTL.{max u v} allowMod (Fintype.card M') (Fintype.card α') rfl rfl hM' h'
      (ULift.up m)
  refine ⟨subst (fun a' : α' => .letter a'.down) φ',
    isAllowed_subst (fun _ => by cases allowMod <;> trivial) hφ'_ok, fun w i => ?_⟩
  let w' : List α' := w.map ULift.up
  have hlen : w'.length = w.length := List.length_map _
  have hmatch : ∀ (a' : α') (j : Fin w.length),
      (PastLTLMod.letter a'.down).eval w j ↔ w'[Fin.cast hlen.symm j] = a' := by
    intro a' j
    rw [show w'[Fin.cast hlen.symm j] = ULift.up w[j] from by simp [w', List.getElem_map]]
    simp only [PastLTLMod.eval_letter]
    exact ⟨fun heq => by cases a'; exact congrArg ULift.up heq, fun heq => congrArg ULift.down heq⟩
  rw [eval_subst _ w w' hlen hmatch, hφ'_eval]
  simp only [Fin.val_cast]
  have htake : w'.take (i.val + 1) = (w.take (i.val + 1)).map ULift.up := by
    simp [w', List.map_take]
  rw [htake, hh'_eq]
  exact ⟨fun heq => congrArg ULift.down heq, fun heq => congrArg ULift.up heq⟩

private theorem monoid_lang_pastLTL (allowMod : Bool) {α M : Type*} [Finite α] [Monoid M] [Finite M]
    (hM : MonoidOk allowMod M) (h : FreeMonoid α →* M) (F : Set M) :
    ∃ (b : Bool) (ψ : PastLTLMod α), IsAllowed allowMod ψ ∧
      PastLTLMod.language b ψ = (h ∘ FreeMonoid.ofList) ⁻¹' F := by
  classical
  have := Fintype.ofFinite M
  choose φM hφM_ok hφM_eval using fun m => monoid_prefix_pastLTL_poly allowMod hM h m
  let ψ : PastLTLMod α :=
    PastLTLMod.anyList ((Finset.univ.filter (fun m : M => m ∈ F)).toList.map φM)
  refine ⟨decide ((1 : M) ∈ F), ψ, IsAllowed.anyList fun χ hχ => ?_, ?_⟩
  · obtain ⟨m, _, rfl⟩ := List.mem_map.mp hχ; exact hφM_ok m
  · ext w
    change (if h0 : w.length = 0 then (decide ((1 : M) ∈ F) = true)
        else ψ.eval w ⟨w.length - 1, by omega⟩) ↔ h (FreeMonoid.ofList w) ∈ F
    cases w with
    | nil => simp
    | cons a t =>
      simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceDIte, ψ, eval_anyList, List.mem_map,
        Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
      have htake : (a :: t).take (t.length + 1 - 1 + 1) = a :: t := by simp
      constructor
      · rintro ⟨_, ⟨m, hmF, rfl⟩, hφ⟩
        rw [hφM_eval, htake] at hφ; rwa [hφ]
      · intro hF
        exact ⟨φM (h (FreeMonoid.ofList (a :: t))), ⟨_, hF, rfl⟩, by rw [hφM_eval, htake]⟩

/-- Every language over a finite alphabet recognized by a finite aperiodic monoid is definable
in pure Past-LTL (`PurePastDefinable`). -/
theorem aperiodic_monoid_purePastDefinable {α M : Type*} [Finite α] [Monoid M] [Finite M]
    (hM : IsAperiodicMonoid M) (h : FreeMonoid α →* M) (F : Set M) :
    PurePastDefinable ((h ∘ FreeMonoid.ofList) ⁻¹' F) :=
  monoid_lang_pastLTL false hM h F

/-- Every language over a finite alphabet recognized by a finite monoid whose maximal subgroups
are all solvable is definable in modular-counting Past-LTL (`ModPastDefinable`). -/
theorem solvable_monoid_modPastDefinable {α M : Type*} [Finite α] [Monoid M] [Finite M]
    (hM : EverySubgroupSolvable M) (h : FreeMonoid α →* M) (F : Set M) :
    ModPastDefinable ((h ∘ FreeMonoid.ofList) ⁻¹' F) := by
  obtain ⟨b, ψ, hok, hlang⟩ := monoid_lang_pastLTL true hM h F
  exact ⟨b, ψ, hok.isModValid, hlang⟩

end Papers.arxiv_2509_24024

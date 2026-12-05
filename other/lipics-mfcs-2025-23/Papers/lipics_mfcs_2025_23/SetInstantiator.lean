module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser, Radu Curticapean, Julian
   Dörfler, and Christian Ikenmeyer, "Which Graph Motif Parameters Count？", lipics-mfcs-2025-23,
   DOI: https://doi.org/10.4230/LIPIcs.MFCS.2025.23. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2025_23.Complexity
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.Tactic.Linarith

/-!
# Computation Paths and Set-Instantiators (Definitions 17–18, Lemma 19)

Formalizes computation paths (`CompPath`, Definition 17), set-instantiators (`SetInstantiator`,
Definition 18), and Lemma 19: every pure ordered graph motif parameter computed by a
polynomial-time type-2 NTM admits a set-instantiator against any ordered target graph.
-/

public section

namespace Papers.lipics_mfcs_2025_23

open Cslib Cslib.Complexity Cslib.Probability Turing.MultiTapeTM

/-- **Definition 17**: A computation path of a type-2 NTM is a finite bitstring combining the
nondeterministic witness bits and the chronological oracle query answer bits. -/
abbrev CompPath := List Bool

/-- Polynomial witness length on vertex-count input `j`. -/
@[expose] noncomputable def Type2NTM.witnessLen (M : Type2NTM) (j : ℕ) : ℕ :=
  M.lenPoly.eval (encNat j).length

/-- Canonical computation path produced by witness `y` when running `M` on `(j, O)`. -/
@[expose] noncomputable def Type2NTM.pathOfWitness (M : Type2NTM) (O : Set (List Bool))
    (j : ℕ) (y : List Bool) : CompPath :=
  y ++ (OracleComp.queriesWith (languageOracle O) (M.program (j, y))).map
    (fun q => @decide (q.2 ∈ O) (Classical.propDecidable _))

/-- `τ` is an accepting computation path of `M` on `(j, O)` if it arises from an accepting
witness `w` of length `M.witnessLen j`. -/
@[expose] def Type2NTM.isAcceptingPath (M : Type2NTM) (O : Set (List Bool)) (j : ℕ)
    (τ : CompPath) : Prop :=
  ∃ w : Fin (M.witnessLen j) → Bool,
    M.accepts O j (List.ofFn w) = true ∧ τ = M.pathOfWitness O j (List.ofFn w)

lemma Type2NTM.pathOfWitness_take {M : Type2NTM} {O₁ O₂ : Set (List Bool)} {j : ℕ}
    {w₁ w₂ : Fin (M.witnessLen j) → Bool}
    (h : M.pathOfWitness O₁ j (List.ofFn w₁) = M.pathOfWitness O₂ j (List.ofFn w₂)) :
    w₁ = w₂ := by
  have htake := congrArg (List.take (M.witnessLen j)) h
  have h₁ : (List.ofFn w₁).length = M.witnessLen j := List.length_ofFn
  have h₂ : (List.ofFn w₂).length = M.witnessLen j := List.length_ofFn
  unfold Type2NTM.pathOfWitness at htake
  conv_lhs at htake => arg 1; rw [← h₁]
  conv_rhs at htake => arg 1; rw [← h₂]
  rw [List.take_left, List.take_left] at htake
  exact List.ofFn_injective htake

lemma Type2NTM.accCount_eq_card_isAcceptingPath (M : Type2NTM) (O : Set (List Bool)) (j : ℕ) :
    M.accCount O j = Nat.card { τ : CompPath // M.isAcceptingPath O j τ } := by
  classical
  rw [Type2NTM.accCount_eq, acceptCount]
  change (Finset.univ.filter fun w : Fin (M.witnessLen j) → Bool =>
      M.accepts O j (List.ofFn w) = true).card = _
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun ⟨w, hw⟩ => ⟨M.pathOfWitness O j (List.ofFn w), ⟨w, hw, rfl⟩⟩
      invFun := fun ⟨τ, hτ⟩ => ⟨Classical.choose hτ, (Classical.choose_spec hτ).1⟩
      left_inv := fun ⟨w, hw⟩ => by
        apply Subtype.ext
        exact (Type2NTM.pathOfWitness_take (Classical.choose_spec
          (⟨w, hw, rfl⟩ : M.isAcceptingPath O j (M.pathOfWitness O j (List.ofFn w)))).2).symm
      right_inv := fun ⟨τ, hτ⟩ => Subtype.ext (Classical.choose_spec hτ).2.symm }

/-- **Definition 18 (Set-instantiator against `(M, G, φ)`)**: embeds the induced subgraph
poset `Finset (Fin g)` of `G` into fixed-size graphs on `Fin j` while preserving `φ` and making
accepting paths downward-monotone via a perception function `perc` (`none` represents `⊤`). -/
structure SetInstantiator {g : ℕ} (M : Type2NTM) (G : SimpleGraph (Fin g))
    (φ : OrderedGraphMotifParam) where
  /-- Common vertex count `j` of all instantiated oracle graphs. -/
  j : ℕ
  /-- Instantiation map sending vertex subsets `S` of `G` to graphs on `Fin j`. -/
  inst : Finset (Fin g) → SimpleGraph (Fin j)
  /-- Perception map assigning a minimal observed vertex subset of `G` (or `⊤ = none`). -/
  perc : CompPath → Option (Finset (Fin g))
  /-- Acceptance iff the perceived subset is contained in `S`. -/
  accept_iff : ∀ (S : Finset (Fin g)) (τ : CompPath),
    M.isAcceptingPath (graphOracle (inst S)) j τ ↔ ∃ S₀, perc τ = some S₀ ∧ S₀ ⊆ S
  /-- Evaluation of `φ` is preserved on every induced subgraph. -/
  eval_eq : ∀ S : Finset (Fin g), φ.eval (inst S) = φ.eval (G.induce (S : Set (Fin g)))

private lemma run_interpret_log {ι γ : Type} (answer : ι → List Bool)
    (prog : OracleComp (fun _ : ι => List Bool) γ) (s : List ι) :
    ((OracleComp.interpret (m := StateM (List ι))
        (fun q => ((fun qs => (answer q, qs ++ [q])) : StateM (List ι) _))
        prog).run s).2 =
      s ++ OracleComp.queriesWith answer prog := by
  induction prog using PFunctor.FreeM.induction generalizing s with
  | pure b =>
    simp [OracleComp.interpret_pure, OracleComp.queriesWith_pure]
    rfl
  | lift_bind q cont ih =>
    rw [show (PFunctor.FreeM.lift q).bind cont = OracleComp.query q >>= cont from rfl,
      OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      OracleComp.queriesWith_query_bind]
    change ((OracleComp.interpret (m := StateM (List ι))
        (fun q => ((fun qs => (answer q, qs ++ [q])) : StateM (List ι) _))
        (cont (answer q))).run (s ++ [q])).2 = _
    rw [ih (answer q) (s ++ [q]), List.append_assoc, List.singleton_append]

private lemma poly_eval_le (p : Polynomial ℕ) (x : ℕ) :
    p.eval x ≤ (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) * (x + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  calc ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i
      ≤ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (x + 1) ^ p.natDegree := by
        refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
        exact (Nat.pow_le_pow_left (Nat.le_succ x) i).trans
          (Nat.pow_le_pow_right (Nat.succ_pos x) (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    _ = (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) * (x + 1) ^ p.natDegree := by
        rw [Finset.sum_mul]

private lemma Type2NTM.exists_query_bound (M : Type2NTM) :
    ∃ C D : ℕ, 1 ≤ C ∧ ∀ (j : ℕ) (y : List Bool), y.length = M.witnessLen j →
      ∀ answer, (OracleComp.queriesWith answer (M.program (j, y))).length ≤
        C * (j.bits.length + 1) ^ D := by
  obtain ⟨k, Control, _, machine, c, d, hrun⟩ :=
    IsOraclePPTOn.exists_run_pure_false_stateM M.isPPT
  let K_L := ∑ i ∈ Finset.range (M.lenPoly.natDegree + 1), M.lenPoly.coeff i
  let D_L := max 1 M.lenPoly.natDegree
  let A := 2 + K_L + 2
  refine ⟨c * A ^ d + 1, D_L * d, Nat.le_add_left 1 _, fun j y hy answer => ?_⟩
  have hst := congrArg Prod.snd (hrun (j, y) (List (Unit × List Bool))
    (fun q qs => (answer q, qs ++ [q])) [])
  change ((OracleComp.interpret (m := StateM (List (Unit × List Bool)))
        (fun q => ((fun qs => (answer q, qs ++ [q])) : StateM _ _))
        (machine.run (pure false) (fun op word => OracleComp.query (op, word))
          (c * ((encPair encNat encBits (j, y)).length + 1) ^ d)
          (encPair encNat encBits (j, y)))).run []).2 =
      ((OracleComp.interpret (m := StateM (List (Unit × List Bool)))
        (fun q => ((fun qs => (answer q, qs ++ [q])) : StateM _ _))
        (M.program (j, y))).run []).2 at hst
  rw [run_interpret_log, run_interpret_log, List.nil_append, List.nil_append] at hst
  have hlen_run :
      (OracleComp.queriesWith answer (machine.run (pure false)
        (fun op word => OracleComp.query (op, word))
        (c * ((encPair encNat encBits (j, y)).length + 1) ^ d)
        (encPair encNat encBits (j, y)))).length ≤
        c * ((encPair encNat encBits (j, y)).length + 1) ^ d := by
    unfold Turing.MultiTapePTM.run Turing.MultiTapePTM.runFrom Turing.MultiTapePTM.runConfigFrom
    rw [OracleComp.queriesWith_map]
    have hfun : (fun choices :
        ReaderT Bool Id (Turing.MultiTapeMachine.Action k Bool Control Unit) =>
        choices <$> (pure false : WordQueryComp Unit Bool)) =
        (fun choices => pure (choices false)) := by
      funext choices; rfl
    rw [hfun]
    exact Turing.MultiTapeMachine.length_queriesWith_runConfigFrom_le machine
      (fun choices => choices false) answer _ _
  have hq_le : (OracleComp.queriesWith answer (M.program (j, y))).length ≤
      c * ((encPair encNat encBits (j, y)).length + 1) ^ d := by
    rw [← hst]; exact hlen_run
  have hb_pos : 1 ≤ j.bits.length + 1 := Nat.succ_pos _
  have hpoly_y : y.length ≤ K_L * (j.bits.length + 1) ^ M.lenPoly.natDegree := by
    rw [hy]; exact poly_eval_le M.lenPoly (encNat j).length
  have hpow1 : j.bits.length ≤ (j.bits.length + 1) ^ D_L :=
    (Nat.le_succ _).trans (Nat.le_self_pow (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one
      (le_max_left 1 M.lenPoly.natDegree))) _)
  have hpowL : (j.bits.length + 1) ^ M.lenPoly.natDegree ≤ (j.bits.length + 1) ^ D_L :=
    Nat.pow_le_pow_right hb_pos (le_max_right 1 M.lenPoly.natDegree)
  have hpow0 : 1 ≤ (j.bits.length + 1) ^ D_L := Nat.one_le_pow _ _ hb_pos
  have henc_len : (encPair encNat encBits (j, y)).length + 1 ≤
      A * (j.bits.length + 1) ^ D_L := by
    rw [length_encPair]
    change 2 * j.bits.length + 1 + y.length + 1 ≤ (2 + K_L + 2) * (j.bits.length + 1) ^ D_L
    have h1 : 2 * j.bits.length ≤ 2 * (j.bits.length + 1) ^ D_L :=
      Nat.mul_le_mul_left 2 hpow1
    have h2 : y.length ≤ K_L * (j.bits.length + 1) ^ D_L :=
      hpoly_y.trans (Nat.mul_le_mul_left K_L hpowL)
    calc 2 * j.bits.length + 1 + y.length + 1
        = 2 * j.bits.length + y.length + 2 := by omega
      _ ≤ 2 * (j.bits.length + 1) ^ D_L + K_L * (j.bits.length + 1) ^ D_L +
            2 * (j.bits.length + 1) ^ D_L := by nlinarith
      _ = (2 + K_L + 2) * (j.bits.length + 1) ^ D_L := by ring
  calc (OracleComp.queriesWith answer (M.program (j, y))).length
      ≤ c * ((encPair encNat encBits (j, y)).length + 1) ^ d := hq_le
    _ ≤ c * (A * (j.bits.length + 1) ^ D_L) ^ d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left henc_len d)
    _ = c * A ^ d * (j.bits.length + 1) ^ (D_L * d) := by
        rw [mul_pow, ← pow_mul]; ring
    _ ≤ (c * A ^ d + 1) * (j.bits.length + 1) ^ (D_L * d) :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ 1)

private lemma exists_two_pow_gt_mul_pow (M D : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ M * (k + 1) ^ D < 2 ^ k := by
  let r := M * (D + 2) ^ D + 1
  refine ⟨(D + 1) * r, Nat.mul_pos (Nat.succ_pos D) (Nat.succ_pos _), ?_⟩
  have hr_pos : 1 ≤ r := Nat.succ_pos _
  have hk_add : (D + 1) * r + 1 ≤ (D + 2) * r := by nlinarith
  have hM_lt : M * (D + 2) ^ D < r := Nat.lt_succ_self _
  have hr_lt : r < 2 ^ r := Nat.lt_two_pow_self
  have hrD_le : r ^ D ≤ (2 ^ r) ^ D := Nat.pow_le_pow_left (le_of_lt hr_lt) D
  have hrD_pos : 0 < r ^ D := pow_pos hr_pos D
  calc M * ((D + 1) * r + 1) ^ D
      ≤ M * ((D + 2) * r) ^ D := Nat.mul_le_mul_left M (Nat.pow_le_pow_left hk_add D)
    _ = (M * (D + 2) ^ D) * r ^ D := by rw [mul_pow]; ring
    _ < r * r ^ D := Nat.mul_lt_mul_of_pos_right hM_lt hrD_pos
    _ ≤ r * (2 ^ r) ^ D := Nat.mul_le_mul_left r hrD_le
    _ < 2 ^ r * (2 ^ r) ^ D := Nat.mul_lt_mul_of_pos_right hr_lt (pow_pos (by positivity) D)
    _ = (2 ^ r) ^ (D + 1) := (pow_succ' (2 ^ r) D).symm
    _ = 2 ^ ((D + 1) * r) := by rw [← pow_mul, mul_comm]

/-- Vertices of `Fin j` mentioned by a single oracle query `q : List Bool`. -/
private noncomputable def queryVertices (j : ℕ) (q : List Bool) : Finset (Fin j) :=
  @dite _ _ (Classical.propDecidable _)
    (fun h : ∃ u v : Fin j, q = encPair encNat encNat (u.1, v.1) =>
      {Classical.choose h, Classical.choose (Classical.choose_spec h)})
    (fun _ => ∅)

private lemma mem_queryVertices_of_eq {j : ℕ} {q : List Bool} {u v : Fin j}
    (hq : q = encPair encNat encNat (u.1, v.1)) :
    u ∈ queryVertices j q ∧ v ∈ queryVertices j q := by
  classical
  have hex : ∃ u' v' : Fin j, q = encPair encNat encNat (u'.1, v'.1) := ⟨u, v, hq⟩
  have hu' : Classical.choose hex = u := by
    have hspec := Classical.choose_spec (Classical.choose_spec hex)
    have hp := (encPair encNat encNat).injective (hq.symm.trans hspec)
    exact Fin.ext (Prod.ext_iff.mp hp).1.symm
  have hv' : Classical.choose (Classical.choose_spec hex) = v := by
    have hspec := Classical.choose_spec (Classical.choose_spec hex)
    have hp := (encPair encNat encNat).injective (hq.symm.trans hspec)
    exact Fin.ext (Prod.ext_iff.mp hp).2.symm
  have hqv : queryVertices j q =
      {Classical.choose hex, Classical.choose (Classical.choose_spec hex)} := by
    unfold queryVertices
    split_ifs
    rfl
  rw [hqv]
  exact ⟨hu' ▸ Finset.mem_insert_self _ _,
    hv' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

private lemma card_queryVertices_le_two (j : ℕ) (q : List Bool) :
    (queryVertices j q).card ≤ 2 := by
  classical
  unfold queryVertices
  split_ifs
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · simp

/-- All vertices of `Fin j` touched by oracle queries of `M.program (j, y)` against `O`. -/
private noncomputable def queriedVertices (M : Type2NTM) (O : Set (List Bool)) (j : ℕ)
    (y : List Bool) : Finset (Fin j) :=
  (OracleComp.queriesWith (languageOracle O) (M.program (j, y))).toFinset.biUnion
    fun q => queryVertices j q.2

private lemma card_queriedVertices_le (M : Type2NTM) (O : Set (List Bool)) (j : ℕ)
    (y : List Bool) {qB : ℕ}
    (hqB : (OracleComp.queriesWith (languageOracle O) (M.program (j, y))).length ≤ qB) :
    (queriedVertices M O j y).card ≤ 2 * qB := by
  unfold queriedVertices
  have h1 : ((OracleComp.queriesWith (languageOracle O) (M.program (j, y))).toFinset.biUnion
      fun q => queryVertices j q.2).card ≤
      ∑ _q ∈ (OracleComp.queriesWith (languageOracle O) (M.program (j, y))).toFinset, 2 := by
    refine (Finset.card_biUnion_le).trans ?_
    exact Finset.sum_le_sum fun q _ => card_queryVertices_le_two j q.2
  have h2 : ∑ _q ∈ (OracleComp.queriesWith (languageOracle O) (M.program (j, y))).toFinset, 2 ≤
      2 * qB := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left 2 ((List.toFinset_card_le _).trans hqB)
  exact h1.trans h2

/-- Block-monotone embedding `Fin g ↪o Fin (g * n)` sending `i ↦ i * n + x i`. -/
private def monotoneBlockEmb {g n : ℕ} (x : Fin g → Fin n) :
    Fin g ↪o Fin (g * n) where
  toFun i := ⟨i.1 * n + (x i).1, by
    have h1 : i.1 * n + (x i).1 < i.1 * n + n := Nat.add_lt_add_left (x i).2 _
    have h2 : (i.1 + 1) * n ≤ g * n := Nat.mul_le_mul_right n i.2
    linarith [Nat.succ_mul i.1 n]⟩
  inj' := fun a b h => by
    have hval := congrArg Fin.val h
    change a.1 * n + (x a).1 = b.1 * n + (x b).1 at hval
    have hab : a.1 = b.1 := by
      rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
      · have : (a.1 + 1) * n ≤ b.1 * n := Nat.mul_le_mul_right n hlt
        nlinarith [(x a).2, (x b).2]
      · exact heq
      · have : (b.1 + 1) * n ≤ a.1 * n := Nat.mul_le_mul_right n hgt
        nlinarith [(x a).2, (x b).2]
    exact Fin.ext hab
  map_rel_iff' := fun {a b} => by
    change a.1 * n + (x a).1 ≤ b.1 * n + (x b).1 ↔ a ≤ b
    constructor
    · intro hle
      by_contra hlt
      have hba : b < a := lt_of_not_ge hlt
      have hmul : (b.1 + 1) * n ≤ a.1 * n := Nat.mul_le_mul_right n hba
      have hx : (x b).1 < n := (x b).2
      nlinarith [Nat.succ_mul b.1 n]
    · intro hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have hmul : (a.1 + 1) * n ≤ b.1 * n := Nat.mul_le_mul_right n hlt
        have hx : (x a).1 < n := (x a).2
        nlinarith [Nat.succ_mul a.1 n]

private lemma monotoneBlockEmb_val {g n : ℕ} (x : Fin g → Fin n) (i : Fin g) :
    (monotoneBlockEmb x i).1 = i.1 * n + (x i).1 := rfl

/-- Pad the induced subgraph `G[S]` onto `Fin j` along `ξ : Fin g ↪o Fin j` with isolated
vertices outside `ξ '' S`. -/
private def padGraph {g j : ℕ} (G : SimpleGraph (Fin g)) (ξ : Fin g ↪o Fin j)
    (S : Finset (Fin g)) : SimpleGraph (Fin j) where
  Adj u v := ∃ a ∈ S, ∃ b ∈ S, G.Adj a b ∧ ξ a = u ∧ ξ b = v
  symm := ⟨fun _ _ ⟨a, ha, b, hb, hadj, h1, h2⟩ =>
    ⟨b, hb, a, ha, (G.adj_comm a b).mp hadj, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨a, _, b, _, hadj, ha, hb⟩ => by
    have := ξ.injective (ha.trans hb.symm)
    subst this
    exact G.loopless.irrefl a hadj⟩

private lemma padGraph_adj_mono {g j : ℕ} {G : SimpleGraph (Fin g)} {ξ : Fin g ↪o Fin j}
    {S₁ S₂ : Finset (Fin g)} (hsub : S₁ ⊆ S₂) {u v : Fin j}
    (hadj : (padGraph G ξ S₁).Adj u v) : (padGraph G ξ S₂).Adj u v := by
  obtain ⟨a, ha, b, hb, hG, rfl, rfl⟩ := hadj
  exact ⟨a, hsub ha, b, hsub hb, hG, rfl, rfl⟩

private lemma padGraph_eval {g j : ℕ} (G : SimpleGraph (Fin g)) (ξ : Fin g ↪o Fin j)
    (S : Finset (Fin g)) (φ : OrderedGraphMotifParam) (hpure : φ.IsPure) :
    φ.eval (padGraph G ξ S) = φ.eval (G.induce (S : Set (Fin g))) := by
  let ι : G.induce (S : Set (Fin g)) ↪og padGraph G ξ S :=
    { toRelEmbedding := (OrderEmbedding.subtype (fun a : Fin g => a ∈ S)).trans ξ
      map_adj_iff' := fun {a b} => by
        change (padGraph G ξ S).Adj (ξ a.1) (ξ b.1) ↔ G.Adj a.1 b.1
        constructor
        · rintro ⟨a', _, b', _, hadj, ha', hb'⟩
          rw [← ξ.injective ha', ← ξ.injective hb']
          exact hadj
        · intro hadj
          exact ⟨a.1, a.2, b.1, b.2, hadj, rfl, rfl⟩ }
  have hiso : ∀ v : Fin j, v ∉ Set.range ι → ∀ w : Fin j, ¬ (padGraph G ξ S).Adj v w := by
    intro v hv w ⟨a, ha, b, _, _, hva, _⟩
    exact hv ⟨⟨a, ha⟩, hva⟩
  rw [OrderedGraphMotifParam.eval_eq, OrderedGraphMotifParam.eval_eq]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  by_cases h0 : t.2 = 0
  · simp [h0]
  · have ht_supp : t.1 ∈ φ.supp :=
      (OrderedGraphMotifParam.mem_supp_iff φ t.1).mpr ⟨t, ht, h0, rfl⟩
    have htpure := hpure t.1 ht_supp
    rw [orderedIndCount_eq_of_isolated_padding htpure ι hiso]

private lemma graphOracle_padGraph_congr {g j : ℕ} (M : Type2NTM) (G : SimpleGraph (Fin g))
    (ξ : Fin g ↪o Fin j) (S₁ S₂ : Finset (Fin g)) (hsub : S₁ ⊆ S₂) (y : List Bool)
    (havoid : ∀ q ∈ OracleComp.queriesWith (languageOracle (graphOracle (padGraph G ξ S₁)))
      (M.program (j, y)), ∀ a b : Fin g, G.Adj a b → a ∈ S₂ → b ∈ S₂ →
        ξ a ∈ queryVertices j q.2 → ξ b ∈ queryVertices j q.2 → a ∈ S₁ ∧ b ∈ S₁) :
    M.accepts (graphOracle (padGraph G ξ S₂)) j y =
        M.accepts (graphOracle (padGraph G ξ S₁)) j y ∧
      OracleComp.queriesWith (languageOracle (graphOracle (padGraph G ξ S₂)))
          (M.program (j, y)) =
        OracleComp.queriesWith (languageOracle (graphOracle (padGraph G ξ S₁)))
          (M.program (j, y)) ∧
      M.pathOfWitness (graphOracle (padGraph G ξ S₂)) j y =
        M.pathOfWitness (graphOracle (padGraph G ξ S₁)) j y := by
  have hcongr := interpret_languageOracle_congr
    (A := graphOracle (padGraph G ξ S₁)) (B := graphOracle (padGraph G ξ S₂))
    (M.program (j, y)) fun q hq => by
      constructor
      · rintro ⟨u, v, hqv, a, ha, b, hb, hG, rfl, rfl⟩
        obtain ⟨hξa, hξb⟩ := mem_queryVertices_of_eq hqv
        obtain ⟨ha₁, hb₁⟩ := havoid q hq a b hG ha hb hξa hξb
        exact ⟨ξ a, ξ b, hqv, a, ha₁, b, hb₁, hG, rfl, rfl⟩
      · rintro ⟨u, v, hqv, hadj⟩
        exact ⟨u, v, hqv, padGraph_adj_mono hsub hadj⟩
  refine ⟨hcongr.1, hcongr.2, ?_⟩
  unfold Type2NTM.pathOfWitness
  rw [hcongr.2]
  congr 1
  refine List.map_congr_left fun q hq => decide_eq_decide.mpr ?_
  constructor
  · rintro ⟨u, v, hqv, a, ha, b, hb, hG, rfl, rfl⟩
    obtain ⟨hξa, hξb⟩ := mem_queryVertices_of_eq hqv
    obtain ⟨ha₁, hb₁⟩ := havoid q hq a b hG ha hb hξa hξb
    exact ⟨ξ a, ξ b, hqv, a, ha₁, b, hb₁, hG, rfl, rfl⟩
  · rintro ⟨u, v, hqv, hadj⟩
    exact ⟨u, v, hqv, padGraph_adj_mono hsub hadj⟩

private lemma exists_good_monotoneBlockEmb {g : ℕ} (hg : 0 < g) (φ : OrderedGraphMotifParam)
    (hpure : φ.IsPure) (M : Type2NTM)
    (hM : ∀ (j : ℕ) (H : SimpleGraph (Fin j)), (M.accCount (graphOracle H) j : ℚ) = φ.eval H)
    (G : SimpleGraph (Fin g)) :
    ∃ (n : ℕ), 0 < n ∧ ∃ (ξ : Fin g ↪o Fin (g * n)),
      ∀ (S : Finset (Fin g)) (v : Fin g), v ∉ S →
        ∀ w : Fin (M.witnessLen (g * n)) → Bool,
          M.accepts (graphOracle (padGraph G ξ S)) (g * n) (List.ofFn w) = true →
            ξ v ∉ queriedVertices M (graphOracle (padGraph G ξ S)) (g * n) (List.ofFn w) := by
  classical
  obtain ⟨C, D, _, hC⟩ := M.exists_query_bound
  let B := Finset.univ.sup fun S : Finset (Fin g) =>
    Int.toNat (φ.eval (G.induce (S : Set (Fin g)))).num
  let M₀ := 2 ^ g * g * (2 * B * C * (g.bits.length + 1) ^ D) + 1
  obtain ⟨k, _, hk_lt⟩ := exists_two_pow_gt_mul_pow M₀ D
  let n := 2 ^ k
  have hn : 0 < n := pow_pos (by norm_num) k
  let j := g * n
  have hbits : j.bits.length ≤ g.bits.length + k := by
    rw [Nat.size_eq_bits_len j, Nat.size_le]
    have hg_lt : g < 2 ^ g.bits.length := lt_two_pow_bits_length g
    calc j = g * 2 ^ k := rfl
      _ < 2 ^ g.bits.length * 2 ^ k := Nat.mul_lt_mul_of_pos_right hg_lt hn
      _ = 2 ^ (g.bits.length + k) := by rw [pow_add]
  have hqB : ∀ y : List Bool, y.length = M.witnessLen j → ∀ answer,
      (OracleComp.queriesWith answer (M.program (j, y))).length ≤
        C * (g.bits.length + 1) ^ D * (k + 1) ^ D := by
    intro y hy answer
    refine (hC j y hy answer).trans ?_
    have hsum : j.bits.length + 1 ≤ (g.bits.length + 1) * (k + 1) := by
      have : 1 ≤ g.bits.length + 1 := Nat.succ_pos _
      nlinarith
    calc C * (j.bits.length + 1) ^ D
        ≤ C * ((g.bits.length + 1) * (k + 1)) ^ D :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left hsum D)
      _ = C * (g.bits.length + 1) ^ D * (k + 1) ^ D := by rw [mul_pow]; ring
  let qB := C * (g.bits.length + 1) ^ D * (k + 1) ^ D
  let Bad (S : Finset (Fin g)) (v : Fin g) : Finset (Fin g → Fin n) :=
    Finset.univ.filter fun x => ∃ w : Fin (M.witnessLen j) → Bool,
      M.accepts (graphOracle (padGraph G (monotoneBlockEmb x) S)) j (List.ofFn w) = true ∧
        monotoneBlockEmb x v ∈ queriedVertices M
          (graphOracle (padGraph G (monotoneBlockEmb x) S)) j (List.ofFn w)
  have hbad_card : ∀ (S : Finset (Fin g)) (v : Fin g), v ∉ S →
      (Bad S v).card ≤ n ^ (g - 1) * (2 * B * qB) := by
    intro S v hvS
    let dropCoord : (Fin g → Fin n) → ({ i : Fin g // i ≠ v } → Fin n) := fun x i => x i.1
    rw [Finset.card_eq_sum_card_fiberwise (f := dropCoord)
      (t := (Finset.univ : Finset ({ i : Fin g // i ≠ v } → Fin n)))
      (fun _ _ => Finset.mem_univ _)]
    have hfib : ∀ y : { i : Fin g // i ≠ v } → Fin n,
        ((Bad S v).filter fun x => dropCoord x = y).card ≤ 2 * B * qB := by
      intro y
      let x₀ : Fin g → Fin n := fun i => if h : i = v then ⟨0, hn⟩ else y ⟨i, h⟩
      let H₀ := padGraph G (monotoneBlockEmb x₀) S
      let W₀ := Finset.univ.filter fun w : Fin (M.witnessLen j) → Bool =>
        M.accepts (graphOracle H₀) j (List.ofFn w) = true
      let Q₀ := W₀.biUnion fun w => queriedVertices M (graphOracle H₀) j (List.ofFn w)
      have hW₀_card : W₀.card ≤ B := by
        have hacc := hM j H₀
        rw [padGraph_eval G (monotoneBlockEmb x₀) S φ hpure] at hacc
        have hnat : M.accCount (graphOracle H₀) j =
            Int.toNat (φ.eval (G.induce (S : Set (Fin g)))).num := by
          have := congrArg Rat.num hacc
          change ((M.accCount (graphOracle H₀) j : ℤ) : ℚ).num = _ at this
          simpa using congrArg Int.toNat this
        have hW₀_eq : W₀.card = M.accCount (graphOracle H₀) j := rfl
        rw [hW₀_eq, hnat]
        exact Finset.le_sup (f := fun S : Finset (Fin g) =>
          Int.toNat (φ.eval (G.induce (S : Set (Fin g)))).num) (Finset.mem_univ S)
      have hQ₀_card : Q₀.card ≤ 2 * B * qB := by
        calc Q₀.card ≤ ∑ _w ∈ W₀, (2 * qB) := by
              refine (Finset.card_biUnion_le).trans ?_
              exact Finset.sum_le_sum fun w _ =>
                card_queriedVertices_le M (graphOracle H₀) j (List.ofFn w)
                  (hqB (List.ofFn w) List.length_ofFn _)
          _ = W₀.card * (2 * qB) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ B * (2 * qB) := Nat.mul_le_mul_right _ hW₀_card
          _ = 2 * B * qB := by ring
      let target := Finset.univ.filter fun a : Fin n =>
        (⟨v.1 * n + a.1, show v.1 * n + a.1 < g * n by
          have h1 : v.1 * n + a.1 < v.1 * n + n := Nat.add_lt_add_left a.2 _
          have h2 : (v.1 + 1) * n ≤ g * n := Nat.mul_le_mul_right n v.2
          linarith [Nat.succ_mul v.1 n]⟩ : Fin j) ∈ Q₀
      have htarget_card : target.card ≤ Q₀.card := by
        refine Finset.card_le_card_of_injOn
          (fun a : Fin n => (⟨v.1 * n + a.1, show v.1 * n + a.1 < g * n by
            have h1 : v.1 * n + a.1 < v.1 * n + n := Nat.add_lt_add_left a.2 _
            have h2 : (v.1 + 1) * n ≤ g * n := Nat.mul_le_mul_right n v.2
            linarith [Nat.succ_mul v.1 n]⟩ : Fin j))
          (fun a ha => (Finset.mem_filter.mp ha).2)
          (fun a₁ _ a₂ _ heq => by
            have hval := congrArg Fin.val heq
            dsimp only at hval
            exact Fin.ext (by omega))
      refine (Finset.card_le_card_of_injOn (fun x => x v) (fun x hx => ?_)
        (fun x₁ hx₁ x₂ hx₂ heq => ?_)).trans (htarget_card.trans hQ₀_card)
      · rcases Finset.mem_filter.mp hx with ⟨hxBad, hdrop⟩
        rcases (Finset.mem_filter.mp hxBad).2 with ⟨w, hw_acc, hw_q⟩
        have hpt : ∀ a ∈ S, monotoneBlockEmb x a = monotoneBlockEmb x₀ a := fun a ha => by
          have hne : a ≠ v := fun he => hvS (he ▸ ha)
          have hda := congrFun hdrop ⟨a, hne⟩
          have hxa : x a = x₀ a := by
            dsimp only [dropCoord, x₀] at hda ⊢
            simp [hne, hda]
          exact Fin.ext (by rw [monotoneBlockEmb_val, monotoneBlockEmb_val, hxa])
        have hpad : padGraph G (monotoneBlockEmb x) S = H₀ := by
          ext u₁ u₂
          simp only [padGraph, H₀]
          constructor
          · rintro ⟨a, ha, b, hb, hadj, rfl, rfl⟩
            exact ⟨a, ha, b, hb, hadj, (hpt a ha).symm, (hpt b hb).symm⟩
          · rintro ⟨a, ha, b, hb, hadj, rfl, rfl⟩
            exact ⟨a, ha, b, hb, hadj, hpt a ha, hpt b hb⟩
        rw [hpad] at hw_acc hw_q
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ?_⟩
        exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_acc⟩, hw_q⟩
      · rcases Finset.mem_filter.mp hx₁ with ⟨_, hdrop₁⟩
        rcases Finset.mem_filter.mp hx₂ with ⟨_, hdrop₂⟩
        funext i
        by_cases hi : i = v
        · subst hi; exact heq
        · exact (congrFun hdrop₁ ⟨i, hi⟩).trans (congrFun hdrop₂ ⟨i, hi⟩).symm
    have hcard_dom : Fintype.card ({ i : Fin g // i ≠ v } → Fin n) = n ^ (g - 1) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      have hsub_card : Fintype.card { i : Fin g // i ≠ v } = g - 1 := by
        have h1 : Fintype.card { i : Fin g // i ≠ v } = (Finset.univ.erase v).card := by
          refine (Fintype.card_congr
            { toFun := fun (i : { i : Fin g // i ≠ v }) =>
                (⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ i.1⟩⟩ :
                  ↥(Finset.univ.erase v))
              invFun := fun (i : ↥(Finset.univ.erase v)) =>
                (⟨i.1, (Finset.mem_erase.mp i.2).1⟩ : { i : Fin g // i ≠ v })
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }).trans (Fintype.card_coe _)
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
      rw [hsub_card]
    calc ∑ y : { i : Fin g // i ≠ v } → Fin n, ((Bad S v).filter fun x => dropCoord x = y).card
        ≤ ∑ _y : { i : Fin g // i ≠ v } → Fin n, (2 * B * qB) :=
          Finset.sum_le_sum fun y _ => hfib y
      _ = Fintype.card ({ i : Fin g // i ≠ v } → Fin n) * (2 * B * qB) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = n ^ (g - 1) * (2 * B * qB) := by rw [hcard_dom]
  let AllBad := (Finset.univ : Finset (Finset (Fin g))).biUnion fun S =>
    ((Finset.univ : Finset (Fin g)).filter fun v => v ∉ S).biUnion fun v => Bad S v
  have hall_card : AllBad.card ≤ 2 ^ g * g * (n ^ (g - 1) * (2 * B * qB)) := by
    calc AllBad.card
        ≤ ∑ S : Finset (Fin g),
            (((Finset.univ : Finset (Fin g)).filter fun v => v ∉ S).biUnion fun v =>
              Bad S v).card := Finset.card_biUnion_le
      _ ≤ ∑ S : Finset (Fin g),
            ∑ v ∈ (Finset.univ : Finset (Fin g)).filter (fun v => v ∉ S), (Bad S v).card :=
          Finset.sum_le_sum fun S _ => Finset.card_biUnion_le
      _ ≤ ∑ S : Finset (Fin g),
            ∑ _v ∈ (Finset.univ : Finset (Fin g)).filter (fun v => v ∉ S),
              n ^ (g - 1) * (2 * B * qB) :=
          Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun v hv =>
            hbad_card S v (Finset.mem_filter.mp hv).2
      _ ≤ ∑ _S : Finset (Fin g),
            ∑ _v ∈ (Finset.univ : Finset (Fin g)), n ^ (g - 1) * (2 * B * qB) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ = 2 ^ g * g * (n ^ (g - 1) * (2 * B * qB)) := by
          simp [Finset.sum_const, smul_eq_mul, Fintype.card_fin, Fintype.card_finset, mul_assoc]
  have hlt_univ : AllBad.card < (Finset.univ : Finset (Fin g → Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hcoeff_lt : 2 ^ g * g * (2 * B * qB) < n := by
      calc 2 ^ g * g * (2 * B * qB)
          = 2 ^ g * g * (2 * B * C * (g.bits.length + 1) ^ D) * (k + 1) ^ D := by
            dsimp [qB]; ring
        _ ≤ M₀ * (k + 1) ^ D := Nat.mul_le_mul_right _ (Nat.le_add_right _ 1)
        _ < 2 ^ k := hk_lt
    have hpow_pos : 0 < n ^ (g - 1) := pow_pos hn _
    have hpow_eq : n * n ^ (g - 1) = n ^ g := by
      have : g = (g - 1) + 1 := (Nat.sub_add_cancel hg).symm
      conv_rhs => rw [this, pow_succ']
    calc AllBad.card
        ≤ 2 ^ g * g * (n ^ (g - 1) * (2 * B * qB)) := hall_card
      _ = (2 ^ g * g * (2 * B * qB)) * n ^ (g - 1) := by ring
      _ < n * n ^ (g - 1) := Nat.mul_lt_mul_of_pos_right hcoeff_lt hpow_pos
      _ = n ^ g := hpow_eq
  obtain ⟨x, _, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
  refine ⟨n, hn, monotoneBlockEmb x, fun S v hvS w hw_acc hq => ?_⟩
  apply hx_not
  refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_univ S, Finset.mem_biUnion.mpr
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvS⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, ⟨w, hw_acc, hq⟩⟩⟩⟩

/-- **Lemma 19**: Every pure ordered graph motif parameter computed by a polynomial-time type-2
NTM `M` admits a set-instantiator against `(M, G, φ)` for every ordered graph `G`. -/
theorem lemma_19 {g : ℕ} (φ : OrderedGraphMotifParam) (hpure : φ.IsPure) (M : Type2NTM)
    (hM : ∀ (j : ℕ) (H : SimpleGraph (Fin j)), (M.accCount (graphOracle H) j : ℚ) = φ.eval H)
    (G : SimpleGraph (Fin g)) :
    Nonempty (SetInstantiator M G φ) := by
  classical
  cases g with
  | zero =>
    refine ⟨{
      j := 0
      inst := fun _ => ⊥
      perc := fun τ => if M.isAcceptingPath (graphOracle (⊥ : SimpleGraph (Fin 0))) 0 τ
        then some ∅ else none
      accept_iff := fun S τ => by
        by_cases hτ : M.isAcceptingPath (graphOracle (⊥ : SimpleGraph (Fin 0))) 0 τ
        · simp [hτ]
        · simp [hτ]
      eval_eq := fun S => by
        let e : (⊥ : SimpleGraph (Fin 0)) ≃og G.induce (S : Set (Fin 0)) :=
          { toEquiv :=
              { toFun := fun i => Fin.elim0 i
                invFun := fun i => Fin.elim0 i.1
                left_inv := fun i => Fin.elim0 i
                right_inv := fun i => Fin.elim0 i.1 }
            map_rel_iff' := fun {a} => Fin.elim0 a
            map_adj_iff' := fun {a} => Fin.elim0 a }
        rw [OrderedGraphMotifParam.eval_eq, OrderedGraphMotifParam.eval_eq]
        congr 1
        refine List.map_congr_left fun t _ => ?_
        rw [orderedIndCount_congr_left t.1.2 e] }⟩
  | succ g' =>
    obtain ⟨n, hn, ξ, hξ⟩ := exists_good_monotoneBlockEmb (Nat.succ_pos g') φ hpure M hM G
    let j := (g' + 1) * n
    let Hall := padGraph G ξ Finset.univ
    let perc : CompPath → Option (Finset (Fin (g' + 1))) := fun τ =>
      if h : M.isAcceptingPath (graphOracle Hall) j τ then
        let w := Classical.choose h
        some (Finset.univ.filter fun v =>
          ξ v ∈ queriedVertices M (graphOracle Hall) j (List.ofFn w))
      else none
    refine ⟨{
      j := j
      inst := padGraph G ξ
      perc := perc
      accept_iff := fun S τ => by
        constructor
        · rintro ⟨w, hw_acc, rfl⟩
          have havoid : ∀ q ∈ OracleComp.queriesWith
              (languageOracle (graphOracle (padGraph G ξ S))) (M.program (j, List.ofFn w)),
              ∀ a b : Fin (g' + 1), G.Adj a b → a ∈ Finset.univ → b ∈ Finset.univ →
                ξ a ∈ queryVertices j q.2 → ξ b ∈ queryVertices j q.2 → a ∈ S ∧ b ∈ S := by
            intro q hq a b _ _ _ hξa hξb
            have hqa : ξ a ∈ queriedVertices M (graphOracle (padGraph G ξ S)) j (List.ofFn w) :=
              Finset.mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hq, hξa⟩
            have hqb : ξ b ∈ queriedVertices M (graphOracle (padGraph G ξ S)) j (List.ofFn w) :=
              Finset.mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hq, hξb⟩
            constructor
            · by_contra ha; exact hξ S a ha w hw_acc hqa
            · by_contra hb; exact hξ S b hb w hw_acc hqb
          obtain ⟨hacc_all, hq_all, hpath_all⟩ :=
            graphOracle_padGraph_congr M G ξ S Finset.univ (Finset.subset_univ S) (List.ofFn w)
              havoid
          have hisAcc : M.isAcceptingPath (graphOracle Hall) j
              (M.pathOfWitness (graphOracle (padGraph G ξ S)) j (List.ofFn w)) :=
            ⟨w, hacc_all.trans hw_acc, hpath_all.symm⟩
          refine ⟨Finset.univ.filter (fun v =>
            ξ v ∈ queriedVertices M (graphOracle Hall) j
              (List.ofFn (Classical.choose hisAcc))), ?_, fun v hv => ?_⟩
          · dsimp only [perc]
            split_ifs with hpos
            · rfl
            · exact absurd hisAcc hpos
          · have hw_eq : Classical.choose hisAcc = w :=
              Type2NTM.pathOfWitness_take
                ((Classical.choose_spec hisAcc).2.symm.trans hpath_all.symm)
            rw [hw_eq] at hv
            have hv_q := (Finset.mem_filter.mp hv).2
            have hv_qS : ξ v ∈
                queriedVertices M (graphOracle (padGraph G ξ S)) j (List.ofFn w) := by
              unfold queriedVertices at hv_q ⊢
              change _ ∈ ((OracleComp.queriesWith (languageOracle (graphOracle Hall))
                (M.program (j, List.ofFn w))).toFinset.biUnion _) at hv_q
              rwa [← hq_all]
            by_contra hvS
            exact hξ S v hvS w hw_acc hv_qS
        · rintro ⟨S₀, hperc, hS₀⟩
          dsimp only [perc] at hperc
          split_ifs at hperc with hisAcc
          have hS₀_eq : Finset.univ.filter (fun v =>
              ξ v ∈ queriedVertices M (graphOracle Hall) j
                (List.ofFn (Classical.choose hisAcc))) = S₀ :=
            Option.some.inj hperc
          let w := Classical.choose hisAcc
          have hw_acc : M.accepts (graphOracle Hall) j (List.ofFn w) = true :=
            (Classical.choose_spec hisAcc).1
          have hw_path : τ = M.pathOfWitness (graphOracle Hall) j (List.ofFn w) :=
            (Classical.choose_spec hisAcc).2
          have hcongr := interpret_languageOracle_congr
            (A := graphOracle Hall) (B := graphOracle (padGraph G ξ S))
            (M.program (j, List.ofFn w)) fun q hq => by
              constructor
              · rintro ⟨u, v, hqv, hadj⟩
                exact ⟨u, v, hqv, padGraph_adj_mono (Finset.subset_univ S) hadj⟩
              · rintro ⟨u, v, hqv, a, _, b, _, hG, rfl, rfl⟩
                obtain ⟨hξa, hξb⟩ := mem_queryVertices_of_eq hqv
                have ha_mem : a ∈ S₀ := by
                  rw [← hS₀_eq]
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ a,
                    Finset.mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hq, hξa⟩⟩
                have hb_mem : b ∈ S₀ := by
                  rw [← hS₀_eq]
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ b,
                    Finset.mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hq, hξb⟩⟩
                exact ⟨ξ a, ξ b, hqv, a, hS₀ ha_mem, b, hS₀ hb_mem, hG, rfl, rfl⟩
          refine ⟨w, hcongr.1.trans hw_acc, ?_⟩
          rw [hw_path]
          unfold Type2NTM.pathOfWitness
          rw [hcongr.2]
          congr 1
          refine List.map_congr_left fun q hq => decide_eq_decide.mpr ?_
          constructor
          · rintro ⟨u, v, hqv, a, _, b, _, hG, rfl, rfl⟩
            obtain ⟨hξa, hξb⟩ := mem_queryVertices_of_eq hqv
            have ha_mem : a ∈ S₀ := by
              rw [← hS₀_eq]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ a,
                Finset.mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hq, hξa⟩⟩
            have hb_mem : b ∈ S₀ := by
              rw [← hS₀_eq]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ b,
                Finset.mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hq, hξb⟩⟩
            exact ⟨ξ a, ξ b, hqv, a, hS₀ ha_mem, b, hS₀ hb_mem, hG, rfl, rfl⟩
          · rintro ⟨u, v, hqv, hadj⟩
            exact ⟨u, v, hqv, padGraph_adj_mono (Finset.subset_univ S) hadj⟩
      eval_eq := fun S => padGraph_eval G ξ S φ hpure }⟩

end Papers.lipics_mfcs_2025_23

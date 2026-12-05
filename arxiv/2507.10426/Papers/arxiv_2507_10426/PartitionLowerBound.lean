module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, Rahul Ilango, Bruno Loff,
   "Communication Complexity is NP-hard", arXiv:2507.10426, https://arxiv.org/abs/2507.10426.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10426.Defs
import CslibFrontier.Computability.Communication.Rectangle
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.Communication.FoolingSet

/-!
# Partition-Number Lower Bounds and Direct Sums (`main.tex:46-48, 155, 162-186`)

Formalizes the general communication-complexity lower bounds via `χ₁(f)` and direct-sum additivity
from `arXiv:2507.10426`:

* `clog_onePartitionNumber_le_communicationComplexity` (`main.tex:46-48`):
  `⌈log₂ χ₁(f)⌉ ≤ CC(f)` for every Boolean communication matrix `f`.
* `clog_onePartitionNumber_add_one_le_communicationComplexity` (`main.tex:162-186`):
  for every non-constant Boolean communication matrix `f`, `⌈log₂ χ₁(f)⌉ + 1 ≤ CC(f)`, proved via
  strong induction on `CC(f)` (`main.tex:174-185`).
* `onePartitionNumber_directSum` and `onePartitionNumber_identityMatrix` (`main.tex:155`):
  `χ₁(diag(f₁, f₂)) = χ₁(f₁) + χ₁(f₂)` and `χ₁(Id_d) = d`.
-/

public section

namespace Papers.arxiv_2507_10426

open Cslib Cslib.Communication

/-! ### Standard bound `CC(f) ≥ ⌈log₂ χ₁(f)⌉` (`main.tex:46-48`) -/

/-- The `1`-monochromatic leaves of any protocol `p` computing `f` form a pairwise disjoint
`1`-partition of `f⁻¹(1)`, bounding `χ₁(f)` by the number of `true`-labelled leaves
(`main.tex:45`). -/
public theorem onePartitionNumber_le_true_leaves {X Y : Type*} {f : X → Y → Bool}
    (p : Protocol X Y Bool) (hp : p.run = f) :
    onePartitionNumber f ≤ Fintype.card {i : Fin p.leafCount // p.leafOutput i = true} := by
  have hcov : Nondeterministic.IsPartitionCover true (fun x y b ↦ f x y = b) Set.univ Set.univ
      (fun i : {i : Fin p.leafCount // p.leafOutput i = true} ↦
        (p.leafAlice i.val, p.leafBob i.val)) := by
    refine ⟨fun i x _ hx y _ hy ↦ ?_, fun x _ y _ hnf ↦ ?_⟩
    · dsimp only
      rw [← hp, Protocol.run_eq_leafOutput hx hy, i.property]
    · have hf : f x y = true := by cases h : f x y <;> simp_all
      have hout : p.leafOutput (p.leaf x y) = true := by
        rw [← Protocol.run_eq_leafOutput_leaf, hp, hf]
      refine ⟨⟨p.leaf x y, hout⟩, ⟨Protocol.mem_leafAlice_leaf, Protocol.mem_leafBob_leaf⟩, ?_⟩
      rintro ⟨i, hi⟩ ⟨hx, hy⟩
      exact Subtype.ext (Protocol.leaf_eq_iff.mpr ⟨hx, hy⟩).symm
  exact hcov.partitionCoverNumber_le

/-- Every protocol `p` computing `f` satisfies `χ₁(f) ≤ 2 ^ p.depth` (`main.tex:45-48`). -/
public theorem onePartitionNumber_le_two_pow_depth {X Y : Type*} {f : X → Y → Bool}
    (p : Protocol X Y Bool) (hp : p.run = f) :
    onePartitionNumber f ≤ (2 ^ p.depth : ℕ) := by
  refine (onePartitionNumber_le_true_leaves p hp).trans ?_
  have hcard : Fintype.card {i : Fin p.leafCount // p.leafOutput i = true} ≤ p.leafCount :=
    (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin p.leafCount)
  exact_mod_cast hcard.trans p.leafCount_le_two_pow_depth

/-- Basic `1`-partition lower bound (`main.tex:46-48`): `CC(f) ≥ ⌈log₂ χ₁(f)⌉` whenever
`χ₁(f) = r` is finite. -/
public theorem clog_onePartitionNumber_le_communicationComplexity {X Y : Type*} {f : X → Y → Bool}
    {r : ℕ} (hr : onePartitionNumber f = r) :
    (Nat.clog 2 r : ℕ∞) ≤ communicationComplexity f := by
  refine Protocol.le_ecomplexityFun_iff.mpr fun p hp ↦ ?_
  have hle : r ≤ 2 ^ p.depth := by
    exact_mod_cast hr ▸ onePartitionNumber_le_two_pow_depth p hp
  exact_mod_cast Nat.clog_le_of_le_pow hle

/-! ### Strengthened bound `CC(f) ≥ ⌈log₂ χ₁(f)⌉ + 1` for non-constant `f` (`main.tex:162-186`) -/

/-- A constant Boolean function has `χ₁(f) ≤ 1` (`0` if constantly `false` or on an empty domain,
`1` if constantly `true` on a non-empty domain; `main.tex:185`). -/
public theorem onePartitionNumber_le_one_of_not_isNonConstantMatrix {X Y : Type*}
    {f : X → Y → Bool} (h : ¬IsNonConstantMatrix f) :
    onePartitionNumber f ≤ 1 := by
  rw [isNonConstantMatrix_iff, not_and_or] at h
  rcases h with hno1 | hno0
  · push Not at hno1
    have h0 : onePartitionNumber f ≤ (0 : ℕ) := by
      rw [onePartitionNumber_le_iff]
      refine ⟨Fin.elim0, isDisjointOnePartition_iff.mpr
        ⟨fun w ↦ w.elim0, fun w₁ ↦ w₁.elim0, fun x y hf ↦ ?_⟩⟩
      exact absurd hf (by simp [hno1 x y])
    exact h0.trans (by norm_num)
  · push Not at hno0
    have h1 : ∀ x y, f x y = true := fun x y ↦ by cases hxy : f x y <;> simp_all
    change onePartitionNumber f ≤ (1 : ℕ)
    rw [onePartitionNumber_le_iff]
    exact ⟨fun _ ↦ (Set.univ, Set.univ), isDisjointOnePartition_iff.mpr
      ⟨fun _ _ _ _ _ ↦ h1 _ _, fun w₁ w₂ _ _ _ _ _ _ ↦ Subsingleton.elim w₁ w₂,
        fun _ _ _ ↦ ⟨0, trivial, trivial⟩⟩⟩

/-- Every non-constant Boolean function requires at least `1` bit of communication
(`main.tex:174`). -/
public theorem one_le_communicationComplexity_of_isNonConstantMatrix {X Y : Type*}
    {f : X → Y → Bool} (hf : IsNonConstantMatrix f) :
    (1 : ℕ∞) ≤ communicationComplexity f := by
  refine Protocol.le_ecomplexityFun_iff.mpr fun p hp ↦ ?_
  cases p with
  | output z =>
    obtain ⟨⟨x₁, y₁, h₁⟩, ⟨x₀, y₀, h₀⟩⟩ := isNonConstantMatrix_iff.mp hf
    have hz₁ : z = true := by simpa [← hp] using h₁
    have hz₀ : z = false := by simpa [← hp] using h₀
    exact Bool.noConfusion (hz₁.symm.trans hz₀)
  | alice _ _ _ | bob _ _ _ =>
    simp

/-- Base case `CC(f) = 1` of `main.tex:174`: if a depth-`1` protocol computes a non-constant
Boolean function `f`, then `χ₁(f) = 1`. -/
public theorem onePartitionNumber_eq_one_of_depth_eq_one {X Y : Type*} {f : X → Y → Bool}
    (hf : IsNonConstantMatrix f) (p : Protocol X Y Bool) (hp : p.run = f) (hd : p.depth = 1) :
    onePartitionNumber f = 1 := by
  obtain ⟨⟨x₁, y₁, h₁⟩, ⟨x₀, y₀, h₀⟩⟩ := isNonConstantMatrix_iff.mp hf
  apply le_antisymm
  · have hlt : Fintype.card {i : Fin p.leafCount // p.leafOutput i = true} < p.leafCount := by
      have hne : p.leafOutput (p.leaf x₀ y₀) ≠ true := by
        rw [← Protocol.run_eq_leafOutput_leaf, hp, h₀]
        decide
      have hcard := Fintype.card_subtype_lt
        (p := fun i : Fin p.leafCount ↦ p.leafOutput i = true) hne
      rwa [Fintype.card_fin] at hcard
    have hleaf : p.leafCount ≤ 2 := by
      simpa [hd] using p.leafCount_le_two_pow_depth
    have hle1 : Fintype.card {i : Fin p.leafCount // p.leafOutput i = true} ≤ 1 := by omega
    exact (onePartitionNumber_le_true_leaves p hp).trans (by exact_mod_cast hle1)
  · refine Nondeterministic.le_partitionCoverNumber_iff.mpr fun r C hC ↦ ?_
    obtain ⟨w, _⟩ := (hC.2 x₁ trivial y₁ trivial (by simp [h₁])).exists
    exact_mod_cast Fin.pos w

/-- Subadditivity of `χ₁(f)` across Alice's message `send : X → Bool` (`main.tex:182-183`). -/
private theorem onePartitionNumber_le_add_aliceSplit {X Y : Type*} (f : X → Y → Bool)
    (send : X → Bool) :
    onePartitionNumber f ≤
      onePartitionNumber (fun (x : {x : X // send x = false}) y ↦ f x.val y) +
        onePartitionNumber (fun (x : {x : X // send x = true}) y ↦ f x.val y) := by
  have hfib := Nondeterministic.partitionCoverNumber_le_sum_fibers
    (z := true) (R := fun x y b ↦ f x y = b) (A := Set.univ) (B := Set.univ)
    send (fun _ : Y ↦ ())
  refine hfib.trans ?_
  rw [Fintype.sum_bool, Fintype.sum_unique, Fintype.sum_unique, add_comm]
  refine add_le_add ?_ ?_
  · refine Nondeterministic.le_partitionCoverNumber_iff.mpr fun r C hC ↦ ?_
    have hcov : Nondeterministic.IsPartitionCover true (fun x y b ↦ f x y = b)
        (Set.univ ∩ send ⁻¹' {false}) (Set.univ ∩ (fun _ : Y ↦ ()) ⁻¹' {()})
        (fun i ↦ (Subtype.val '' (C i).1, (C i).2)) := by
      refine ⟨?_, fun x hx y _ hnf ↦ ?_⟩
      · rintro i x _ ⟨x', hx', rfl⟩ y _ hy
        exact hC.1 i x' trivial hx' y trivial hy
      · obtain ⟨w, ⟨hxw, hyw⟩, huniq⟩ := hC.2 ⟨x, hx.2⟩ trivial y trivial hnf
        refine ⟨w, ⟨⟨⟨x, hx.2⟩, hxw, rfl⟩, hyw⟩, ?_⟩
        rintro w' ⟨⟨x', hx', hval⟩, hy'⟩
        have hxeq : x' = ⟨x, hx.2⟩ := Subtype.ext hval
        exact huniq w' ⟨hxeq ▸ hx', hy'⟩
    exact hcov.partitionCoverNumber_le.trans_eq (by simp)
  · refine Nondeterministic.le_partitionCoverNumber_iff.mpr fun r C hC ↦ ?_
    have hcov : Nondeterministic.IsPartitionCover true (fun x y b ↦ f x y = b)
        (Set.univ ∩ send ⁻¹' {true}) (Set.univ ∩ (fun _ : Y ↦ ()) ⁻¹' {()})
        (fun i ↦ (Subtype.val '' (C i).1, (C i).2)) := by
      refine ⟨?_, fun x hx y _ hnf ↦ ?_⟩
      · rintro i x _ ⟨x', hx', rfl⟩ y _ hy
        exact hC.1 i x' trivial hx' y trivial hy
      · obtain ⟨w, ⟨hxw, hyw⟩, huniq⟩ := hC.2 ⟨x, hx.2⟩ trivial y trivial hnf
        refine ⟨w, ⟨⟨⟨x, hx.2⟩, hxw, rfl⟩, hyw⟩, ?_⟩
        rintro w' ⟨⟨x', hx', hval⟩, hy'⟩
        have hxeq : x' = ⟨x, hx.2⟩ := Subtype.ext hval
        exact huniq w' ⟨hxeq ▸ hx', hy'⟩
    exact hcov.partitionCoverNumber_le.trans_eq (by simp)

/-- Subadditivity of `χ₁(f)` across Bob's message `send : Y → Bool` (`main.tex:182-183`). -/
private theorem onePartitionNumber_le_add_bobSplit {X Y : Type*} (f : X → Y → Bool)
    (send : Y → Bool) :
    onePartitionNumber f ≤
      onePartitionNumber (fun x (y : {y : Y // send y = false}) ↦ f x y.val) +
        onePartitionNumber (fun x (y : {y : Y // send y = true}) ↦ f x y.val) := by
  have hfib := Nondeterministic.partitionCoverNumber_le_sum_fibers
    (z := true) (R := fun x y b ↦ f x y = b) (A := Set.univ) (B := Set.univ)
    (fun _ : X ↦ ()) send
  refine hfib.trans ?_
  rw [Fintype.sum_unique, Fintype.sum_bool, add_comm]
  refine add_le_add ?_ ?_
  · refine Nondeterministic.le_partitionCoverNumber_iff.mpr fun r C hC ↦ ?_
    have hcov : Nondeterministic.IsPartitionCover true (fun x y b ↦ f x y = b)
        (Set.univ ∩ (fun _ : X ↦ ()) ⁻¹' {()}) (Set.univ ∩ send ⁻¹' {false})
        (fun i ↦ ((C i).1, Subtype.val '' (C i).2)) := by
      refine ⟨?_, fun x _ y hy hnf ↦ ?_⟩
      · rintro i x _ hx y _ ⟨y', hy', rfl⟩
        exact hC.1 i x trivial hx y' trivial hy'
      · obtain ⟨w, ⟨hxw, hyw⟩, huniq⟩ := hC.2 x trivial ⟨y, hy.2⟩ trivial hnf
        refine ⟨w, ⟨hxw, ⟨⟨y, hy.2⟩, hyw, rfl⟩⟩, ?_⟩
        rintro w' ⟨hx', ⟨y', hy', hval⟩⟩
        have hyeq : y' = ⟨y, hy.2⟩ := Subtype.ext hval
        exact huniq w' ⟨hx', hyeq ▸ hy'⟩
    exact hcov.partitionCoverNumber_le.trans_eq (by simp)
  · refine Nondeterministic.le_partitionCoverNumber_iff.mpr fun r C hC ↦ ?_
    have hcov : Nondeterministic.IsPartitionCover true (fun x y b ↦ f x y = b)
        (Set.univ ∩ (fun _ : X ↦ ()) ⁻¹' {()}) (Set.univ ∩ send ⁻¹' {true})
        (fun i ↦ ((C i).1, Subtype.val '' (C i).2)) := by
      refine ⟨?_, fun x _ y hy hnf ↦ ?_⟩
      · rintro i x _ hx y _ ⟨y', hy', rfl⟩
        exact hC.1 i x trivial hx y' trivial hy'
      · obtain ⟨w, ⟨hxw, hyw⟩, huniq⟩ := hC.2 x trivial ⟨y, hy.2⟩ trivial hnf
        refine ⟨w, ⟨hxw, ⟨⟨y, hy.2⟩, hyw, rfl⟩⟩, ?_⟩
        rintro w' ⟨hx', ⟨y', hy', hval⟩⟩
        have hyeq : y' = ⟨y, hy.2⟩ := Subtype.ext hval
        exact huniq w' ⟨hx', hyeq ▸ hy'⟩
    exact hcov.partitionCoverNumber_le.trans_eq (by simp)

/-- Extending a protocol on Alice's subtype `{x : X // P x}` to `X` without increasing depth
(`main.tex:179`). -/
private noncomputable def liftAliceBranch {X Y : Type*} {P : X → Prop}
    (q : Protocol {x : X // P x} Y Bool) : Protocol X Y Bool := by
  classical
  exact if hne : Nonempty {x : X // P x} then
    q.comap (fun x ↦ if hx : P x then ⟨x, hx⟩ else hne.some) id
  else
    .output false

private theorem run_liftAliceBranch {X Y : Type*} {P : X → Prop}
    (q : Protocol {x : X // P x} Y Bool) {x : X} (hx : P x) (y : Y) :
    (liftAliceBranch q).run x y = q.run ⟨x, hx⟩ y := by
  have hne : Nonempty {x : X // P x} := ⟨⟨x, hx⟩⟩
  simp [liftAliceBranch, hne, hx]

private theorem depth_liftAliceBranch_le {X Y : Type*} {P : X → Prop}
    (q : Protocol {x : X // P x} Y Bool) :
    (liftAliceBranch q).depth ≤ q.depth := by
  classical
  by_cases hne : Nonempty {x : X // P x} <;> simp [liftAliceBranch, hne]

/-- Extending a protocol on Bob's subtype `{y : Y // P y}` to `Y` without increasing depth
(`main.tex:179`). -/
private noncomputable def liftBobBranch {X Y : Type*} {P : Y → Prop}
    (q : Protocol X {y : Y // P y} Bool) : Protocol X Y Bool := by
  classical
  exact if hne : Nonempty {y : Y // P y} then
    q.comap id (fun y ↦ if hy : P y then ⟨y, hy⟩ else hne.some)
  else
    .output false

private theorem run_liftBobBranch {X Y : Type*} {P : Y → Prop}
    (q : Protocol X {y : Y // P y} Bool) (x : X) {y : Y} (hy : P y) :
    (liftBobBranch q).run x y = q.run x ⟨y, hy⟩ := by
  have hne : Nonempty {y : Y // P y} := ⟨⟨y, hy⟩⟩
  simp [liftBobBranch, hne, hy]

private theorem depth_liftBobBranch_le {X Y : Type*} {P : Y → Prop}
    (q : Protocol X {y : Y // P y} Bool) :
    (liftBobBranch q).depth ≤ q.depth := by
  classical
  by_cases hne : Nonempty {y : Y // P y} <;> simp [liftBobBranch, hne]

/-- Exact Bellman equation at the root of an optimal Alice-first protocol (`main.tex:179`):
`CC(f) = 1 + max(CC(f₀), CC(f₁))`. -/
private theorem optimal_alice_step {X Y : Type*} {f : X → Y → Bool} {send : X → Bool}
    {p₀ p₁ : Protocol X Y Bool} {s : ℕ}
    (hp : (Protocol.alice send p₀ p₁).run = f)
    (hopt : communicationComplexity f = (s : ℕ∞))
    (hs : (Protocol.alice send p₀ p₁).depth = s) :
    ∃ d₀ d₁ : ℕ,
      communicationComplexity (fun (x : {x : X // send x = false}) y ↦ f x.val y) = d₀ ∧
      communicationComplexity (fun (x : {x : X // send x = true}) y ↦ f x.val y) = d₁ ∧
      s = 1 + max d₀ d₁ := by
  let f₀ : {x : X // send x = false} → Y → Bool := fun x y ↦ f x.val y
  let f₁ : {x : X // send x = true} → Y → Bool := fun x y ↦ f x.val y
  have hp₀ : (p₀.comap Subtype.val id).run = f₀ := by
    funext ⟨x, hx⟩ y
    have h := congrFun₂ hp x y
    simpa [Protocol.run_alice, hx, f₀] using h
  have hp₁ : (p₁.comap Subtype.val id).run = f₁ := by
    funext ⟨x, hx⟩ y
    have h := congrFun₂ hp x y
    simpa [Protocol.run_alice, hx, f₁] using h
  have hle₀ : communicationComplexity f₀ ≤ p₀.depth := by
    simpa using Protocol.ecomplexityFun_le_depth hp₀
  have hle₁ : communicationComplexity f₁ ≤ p₁.depth := by
    simpa using Protocol.ecomplexityFun_le_depth hp₁
  obtain ⟨d₀, hd₀⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle₀)
  obtain ⟨d₁, hd₁⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle₁)
  obtain ⟨q₀, hq₀, hqd₀⟩ := Protocol.ecomplexityFun_le_iff.mp hd₀.symm.le
  obtain ⟨q₁, hq₁, hqd₁⟩ := Protocol.ecomplexityFun_le_iff.mp hd₁.symm.le
  refine ⟨d₀, d₁, hd₀.symm, hd₁.symm, le_antisymm ?_ ?_⟩
  · let q : Protocol X Y Bool := .alice send (liftAliceBranch q₀) (liftAliceBranch q₁)
    have hqrun : q.run = f := by
      funext x y
      cases hx : send x
      · simpa [q, hx, run_liftAliceBranch q₀ hx] using congrFun₂ hq₀ ⟨x, hx⟩ y
      · simpa [q, hx, run_liftAliceBranch q₁ hx] using congrFun₂ hq₁ ⟨x, hx⟩ y
    have hqdepth : q.depth ≤ 1 + max d₀ d₁ := by
      have h0 := (depth_liftAliceBranch_le q₀).trans hqd₀
      have h1 := (depth_liftAliceBranch_le q₁).trans hqd₁
      simp only [q, Protocol.depth_alice]
      omega
    have hs_le : (s : ℕ∞) ≤ q.depth := hopt ▸ Protocol.ecomplexityFun_le_depth hqrun
    exact (ENat.natCast_le_natCast.mp hs_le).trans hqdepth
  · have hd₀_le : d₀ ≤ p₀.depth := by exact_mod_cast hd₀ ▸ hle₀
    have hd₁_le : d₁ ≤ p₁.depth := by exact_mod_cast hd₁ ▸ hle₁
    simp only [Protocol.depth_alice] at hs
    omega

/-- Exact Bellman equation at the root of an optimal Bob-first protocol (`main.tex:179`). -/
private theorem optimal_bob_step {X Y : Type*} {f : X → Y → Bool} {send : Y → Bool}
    {p₀ p₁ : Protocol X Y Bool} {s : ℕ}
    (hp : (Protocol.bob send p₀ p₁).run = f)
    (hopt : communicationComplexity f = (s : ℕ∞))
    (hs : (Protocol.bob send p₀ p₁).depth = s) :
    ∃ d₀ d₁ : ℕ,
      communicationComplexity (fun x (y : {y : Y // send y = false}) ↦ f x y.val) = d₀ ∧
      communicationComplexity (fun x (y : {y : Y // send y = true}) ↦ f x y.val) = d₁ ∧
      s = 1 + max d₀ d₁ := by
  let f₀ : X → {y : Y // send y = false} → Bool := fun x y ↦ f x y.val
  let f₁ : X → {y : Y // send y = true} → Bool := fun x y ↦ f x y.val
  have hp₀ : (p₀.comap id Subtype.val).run = f₀ := by
    funext x ⟨y, hy⟩
    have h := congrFun₂ hp x y
    simpa [Protocol.run_bob, hy, f₀] using h
  have hp₁ : (p₁.comap id Subtype.val).run = f₁ := by
    funext x ⟨y, hy⟩
    have h := congrFun₂ hp x y
    simpa [Protocol.run_bob, hy, f₁] using h
  have hle₀ : communicationComplexity f₀ ≤ p₀.depth := by
    simpa using Protocol.ecomplexityFun_le_depth hp₀
  have hle₁ : communicationComplexity f₁ ≤ p₁.depth := by
    simpa using Protocol.ecomplexityFun_le_depth hp₁
  obtain ⟨d₀, hd₀⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle₀)
  obtain ⟨d₁, hd₁⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle₁)
  obtain ⟨q₀, hq₀, hqd₀⟩ := Protocol.ecomplexityFun_le_iff.mp hd₀.symm.le
  obtain ⟨q₁, hq₁, hqd₁⟩ := Protocol.ecomplexityFun_le_iff.mp hd₁.symm.le
  refine ⟨d₀, d₁, hd₀.symm, hd₁.symm, le_antisymm ?_ ?_⟩
  · let q : Protocol X Y Bool := .bob send (liftBobBranch q₀) (liftBobBranch q₁)
    have hqrun : q.run = f := by
      funext x y
      cases hy : send y
      · simpa [q, hy, run_liftBobBranch q₀ x hy] using congrFun₂ hq₀ x ⟨y, hy⟩
      · simpa [q, hy, run_liftBobBranch q₁ x hy] using congrFun₂ hq₁ x ⟨y, hy⟩
    have hqdepth : q.depth ≤ 1 + max d₀ d₁ := by
      have h0 := (depth_liftBobBranch_le q₀).trans hqd₀
      have h1 := (depth_liftBobBranch_le q₁).trans hqd₁
      simp only [q, Protocol.depth_bob]
      omega
    have hs_le : (s : ℕ∞) ≤ q.depth := hopt ▸ Protocol.ecomplexityFun_le_depth hqrun
    exact (ENat.natCast_le_natCast.mp hs_le).trans hqdepth
  · have hd₀_le : d₀ ≤ p₀.depth := by exact_mod_cast hd₀ ▸ hle₀
    have hd₁_le : d₁ ≤ p₁.depth := by exact_mod_cast hd₁ ▸ hle₁
    simp only [Protocol.depth_bob] at hs
    omega

/-- Arithmetic ceiling-logarithm step `main.tex:180-182`:
`1 + Nat.clog 2 (a + b) ≤ 2 + max (Nat.clog 2 a) (Nat.clog 2 b)`. -/
private theorem one_add_clog_add_le (a b : ℕ) :
    1 + Nat.clog 2 (a + b) ≤ 2 + max (Nat.clog 2 a) (Nat.clog 2 b) := by
  let m := max (Nat.clog 2 a) (Nat.clog 2 b)
  have ha : a ≤ 2 ^ m :=
    (Nat.le_pow_clog Nat.one_lt_two a).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hb : b ≤ 2 ^ m :=
    (Nat.le_pow_clog Nat.one_lt_two b).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hab : a + b ≤ 2 ^ (m + 1) := by
    rw [Nat.pow_succ]
    omega
  have hclog : Nat.clog 2 (a + b) ≤ m + 1 := Nat.clog_le_of_le_pow hab
  omega

/-- Strong induction on `s = CC(f)` proving `⌈log₂ χ₁(f)⌉ + 1 ≤ s` for every non-constant `f` with
`CC(f) = s` (`main.tex:174-185`). -/
private theorem clog_add_one_le_of_cc_eq.{u, v} :
    ∀ (s : ℕ) {X : Type u} {Y : Type v} (f : X → Y → Bool),
      IsNonConstantMatrix f → communicationComplexity f = (s : ℕ∞) →
      ∃ r : ℕ, onePartitionNumber f = r ∧ Nat.clog 2 r + 1 ≤ s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro X Y f hf hcc
    have hs1 : 1 ≤ s := by
      have h1 := one_le_communicationComplexity_of_isNonConstantMatrix hf
      rw [hcc] at h1
      exact_mod_cast h1
    have hnetop : Protocol.ecomplexity (fun x y z ↦ f x y = z) Set.univ Set.univ ≠ ⊤ := by
      change communicationComplexity f ≠ ⊤
      rw [hcc]
      exact ENat.natCast_ne_top s
    obtain ⟨p, hp_solves, hp_depth⟩ :=
      Protocol.exists_solves_depth_eq_ecomplexity (Protocol.ecomplexity_ne_top_iff.mp hnetop)
    have hp : p.run = f := Protocol.solves_univ_iff.mp hp_solves
    have hpd : p.depth = s := by
      have : (p.depth : ℕ∞) = (s : ℕ∞) := hp_depth.trans hcc
      exact_mod_cast this
    rcases eq_or_lt_of_le hs1 with rfl | hs_gt
    · exact ⟨1, onePartitionNumber_eq_one_of_depth_eq_one hf p hp hpd, by simp⟩
    · cases p with
      | output _ => simp at hpd; omega
      | alice send p₀ p₁ =>
        let f₀ : {x : X // send x = false} → Y → Bool := fun x y ↦ f x.val y
        let f₁ : {x : X // send x = true} → Y → Bool := fun x y ↦ f x.val y
        obtain ⟨d₀, d₁, hd₀, hd₁, hs_eq⟩ := optimal_alice_step hp hcc hpd
        have hbound : ∀ {A : Type u} (g : A → Y → Bool) (d : ℕ),
            communicationComplexity g = d → d < s →
            ∃ r : ℕ, onePartitionNumber g = r ∧ Nat.clog 2 r + 2 ≤ s := by
          intro A g d hgd hdlt
          by_cases hg : IsNonConstantMatrix g
          · obtain ⟨r, hr, hle⟩ := ih d hdlt g hg hgd
            exact ⟨r, hr, by omega⟩
          · have hrle := onePartitionNumber_le_one_of_not_isNonConstantMatrix hg
            obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp) hrle)
            have hr1 : r ≤ 1 := by exact_mod_cast hr ▸ hrle
            have hclog0 : Nat.clog 2 r = 0 := Nat.clog_of_right_le_one hr1 2
            exact ⟨r, hr.symm, by omega⟩
        obtain ⟨r₀, hr₀, hb₀⟩ := hbound f₀ d₀ hd₀ (by omega)
        obtain ⟨r₁, hr₁, hb₁⟩ := hbound f₁ d₁ hd₁ (by omega)
        have hsub : onePartitionNumber f ≤ ((r₀ + r₁ : ℕ) : ℕ∞) := by
          simpa [f₀, f₁, hr₀, hr₁] using onePartitionNumber_le_add_aliceSplit f send
        obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp
          (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hsub)
        have hrr : r ≤ r₀ + r₁ := by exact_mod_cast hr ▸ hsub
        have hclog_le : Nat.clog 2 r ≤ Nat.clog 2 (r₀ + r₁) := Nat.clog_mono_right 2 hrr
        have hcalc := one_add_clog_add_le r₀ r₁
        exact ⟨r, hr.symm, by omega⟩
      | bob send p₀ p₁ =>
        let f₀ : X → {y : Y // send y = false} → Bool := fun x y ↦ f x y.val
        let f₁ : X → {y : Y // send y = true} → Bool := fun x y ↦ f x y.val
        obtain ⟨d₀, d₁, hd₀, hd₁, hs_eq⟩ := optimal_bob_step hp hcc hpd
        have hbound : ∀ {B : Type v} (g : X → B → Bool) (d : ℕ),
            communicationComplexity g = d → d < s →
            ∃ r : ℕ, onePartitionNumber g = r ∧ Nat.clog 2 r + 2 ≤ s := by
          intro B g d hgd hdlt
          by_cases hg : IsNonConstantMatrix g
          · obtain ⟨r, hr, hle⟩ := ih d hdlt g hg hgd
            exact ⟨r, hr, by omega⟩
          · have hrle := onePartitionNumber_le_one_of_not_isNonConstantMatrix hg
            obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp) hrle)
            have hr1 : r ≤ 1 := by exact_mod_cast hr ▸ hrle
            have hclog0 : Nat.clog 2 r = 0 := Nat.clog_of_right_le_one hr1 2
            exact ⟨r, hr.symm, by omega⟩
        obtain ⟨r₀, hr₀, hb₀⟩ := hbound f₀ d₀ hd₀ (by omega)
        obtain ⟨r₁, hr₁, hb₁⟩ := hbound f₁ d₁ hd₁ (by omega)
        have hsub : onePartitionNumber f ≤ ((r₀ + r₁ : ℕ) : ℕ∞) := by
          simpa [f₀, f₁, hr₀, hr₁] using onePartitionNumber_le_add_bobSplit f send
        obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp
          (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hsub)
        have hrr : r ≤ r₀ + r₁ := by exact_mod_cast hr ▸ hsub
        have hclog_le : Nat.clog 2 r ≤ Nat.clog 2 (r₀ + r₁) := Nat.clog_mono_right 2 hrr
        have hcalc := one_add_clog_add_le r₀ r₁
        exact ⟨r, hr.symm, by omega⟩

/-- **The `+ 1` partition-number lower bound (`main.tex:162-186`):**
for every non-constant Boolean communication matrix `f : X → Y → Bool`,
`CC(f) ≥ ⌈log₂ χ₁(f)⌉ + 1`. -/
public theorem clog_onePartitionNumber_add_one_le_communicationComplexity {X Y : Type*}
    {f : X → Y → Bool} (hf : IsNonConstantMatrix f) {r : ℕ} (hr : onePartitionNumber f = r) :
    ((Nat.clog 2 r + 1 : ℕ) : ℕ∞) ≤ communicationComplexity f := by
  by_cases htop : communicationComplexity f = ⊤
  · simp [htop]
  · obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp htop
    obtain ⟨r', hr', hle⟩ := clog_add_one_le_of_cc_eq s f hf hs.symm
    have hreq : r = r' := by
      have : (r : ℕ∞) = (r' : ℕ∞) := hr.symm.trans hr'
      exact_mod_cast this
    rw [← hs, hreq]
    exact_mod_cast hle

/-! ### Direct-sum additivity of `χ₁` and `χ₁(Id_d) = d` (`main.tex:155`) -/

/-- Direct-sum additivity of `χ₁` (`main.tex:149-155`):
`χ₁(diag(f₁, f₂)) = χ₁(f₁) + χ₁(f₂)`. -/
public theorem onePartitionNumber_directSum {X₁ Y₁ X₂ Y₂ : Type*} (f₁ : X₁ → Y₁ → Bool)
    (f₂ : X₂ → Y₂ → Bool) :
    onePartitionNumber (directSum f₁ f₂) = onePartitionNumber f₁ + onePartitionNumber f₂ := by
  apply le_antisymm
  · by_cases htop : onePartitionNumber f₁ = ⊤ ∨ onePartitionNumber f₂ = ⊤
    · rcases htop with h | h <;> simp [h]
    · push Not at htop
      obtain ⟨r₁, hr₁⟩ := ENat.ne_top_iff_exists.mp htop.1
      obtain ⟨r₂, hr₂⟩ := ENat.ne_top_iff_exists.mp htop.2
      obtain ⟨C₁, hC₁_raw⟩ := onePartitionNumber_le_iff.mp hr₁.ge
      obtain ⟨C₂, hC₂_raw⟩ := onePartitionNumber_le_iff.mp hr₂.ge
      have hC₁ := isDisjointOnePartition_iff.mp hC₁_raw
      have hC₂ := isDisjointOnePartition_iff.mp hC₂_raw
      rw [← hr₁, ← hr₂, ← Nat.cast_add, onePartitionNumber_le_iff]
      let C : Fin r₁ ⊕ Fin r₂ → Set (X₁ ⊕ X₂) × Set (Y₁ ⊕ Y₂)
        | .inl i => (Sum.inl '' (C₁ i).1, Sum.inl '' (C₁ i).2)
        | .inr j => (Sum.inr '' (C₂ j).1, Sum.inr '' (C₂ j).2)
      refine ⟨C ∘ (finSumFinEquiv (m := r₁) (n := r₂)).symm,
        isDisjointOnePartition_iff.mpr ⟨fun w ↦ ?_, fun w₁ w₂ x y hx₁ hy₁ hx₂ hy₂ ↦ ?_,
          fun x y hxy ↦ ?_⟩⟩
      · rcases h : finSumFinEquiv.symm w with i | j <;>
          simp only [Function.comp_apply, h, C]
        · rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨y₁, hy₁, rfl⟩
          exact hC₁.1 i x₁ hx₁ y₁ hy₁
        · rintro _ ⟨x₂, hx₂, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
          exact hC₂.1 j x₂ hx₂ y₂ hy₂
      · apply finSumFinEquiv.symm.injective
        rcases h₁ : finSumFinEquiv.symm w₁ with i₁ | j₁ <;>
          rcases h₂ : finSumFinEquiv.symm w₂ with i₂ | j₂ <;>
          simp only [Function.comp_apply, h₁, h₂, C] at hx₁ hy₁ hx₂ hy₂
        · obtain ⟨x₁, hx₁', rfl⟩ := hx₁
          obtain ⟨y₁, hy₁', rfl⟩ := hy₁
          obtain ⟨x₁'', hx₂', hxeq⟩ := hx₂
          obtain ⟨y₁'', hy₂', hyeq⟩ := hy₂
          cases hxeq; cases hyeq
          exact congrArg Sum.inl (hC₁.2.1 i₁ i₂ x₁ y₁ hx₁' hy₁' hx₂' hy₂')
        · obtain ⟨_, _, rfl⟩ := hx₁
          obtain ⟨_, _, h⟩ := hx₂
          cases h
        · obtain ⟨_, _, rfl⟩ := hx₁
          obtain ⟨_, _, h⟩ := hx₂
          cases h
        · obtain ⟨x₂, hx₁', rfl⟩ := hx₁
          obtain ⟨y₂, hy₁', rfl⟩ := hy₁
          obtain ⟨x₂'', hx₂', hxeq⟩ := hx₂
          obtain ⟨y₂'', hy₂', hyeq⟩ := hy₂
          cases hxeq; cases hyeq
          exact congrArg Sum.inr (hC₂.2.1 j₁ j₂ x₂ y₂ hx₁' hy₁' hx₂' hy₂')
      · cases x with
        | inl x₁ =>
          cases y with
          | inl y₁ =>
            obtain ⟨i, hx, hy⟩ := hC₁.2.2 x₁ y₁ hxy
            exact ⟨finSumFinEquiv (.inl i), by simp [C, hx, hy]⟩
          | inr y₂ => simp at hxy
        | inr x₂ =>
          cases y with
          | inl y₁ => simp at hxy
          | inr y₂ =>
            obtain ⟨j, hx, hy⟩ := hC₂.2.2 x₂ y₂ hxy
            exact ⟨finSumFinEquiv (.inr j), by simp [C, hx, hy]⟩
  · refine Nondeterministic.le_partitionCoverNumber_iff.mpr fun r C hC ↦ ?_
    classical
    let touches₁ (w : Fin r) : Prop := ∃ x₁ y₁, Sum.inl x₁ ∈ (C w).1 ∧ Sum.inl y₁ ∈ (C w).2
    have hnot_both : ∀ w : Fin r, touches₁ w →
        ∀ x₂ y₂, ¬(Sum.inr x₂ ∈ (C w).1 ∧ Sum.inr y₂ ∈ (C w).2) := by
      rintro w ⟨x₁, y₁, hx₁, _⟩ x₂ y₂ ⟨_, hy₂⟩
      have h0 := hC.1 w (.inl x₁) trivial hx₁ (.inr y₂) trivial hy₂
      simp at h0
    let κ₁ := {w : Fin r // touches₁ w}
    let κ₂ := {w : Fin r // ¬touches₁ w}
    have hcov₁ : Nondeterministic.IsPartitionCover true (fun x y b ↦ f₁ x y = b) Set.univ Set.univ
        (fun u : κ₁ ↦ ({x₁ | Sum.inl x₁ ∈ (C u.val).1}, {y₁ | Sum.inl y₁ ∈ (C u.val).2})) := by
      refine ⟨fun u x₁ _ hx₁ y₁ _ hy₁ ↦ ?_, fun x₁ _ y₁ _ hnf ↦ ?_⟩
      · simpa using hC.1 u.val (.inl x₁) trivial hx₁ (.inl y₁) trivial hy₁
      · obtain ⟨w, ⟨hx, hy⟩, huniq⟩ := hC.2 (.inl x₁) trivial (.inl y₁) trivial
          (by simpa using hnf)
        refine ⟨⟨w, ⟨x₁, y₁, hx, hy⟩⟩, ⟨hx, hy⟩, fun ⟨w', _⟩ ⟨hx', hy'⟩ ↦ ?_⟩
        exact Subtype.ext (huniq w' ⟨hx', hy'⟩)
    have hcov₂ : Nondeterministic.IsPartitionCover true (fun x y b ↦ f₂ x y = b) Set.univ Set.univ
        (fun v : κ₂ ↦ ({x₂ | Sum.inr x₂ ∈ (C v.val).1}, {y₂ | Sum.inr y₂ ∈ (C v.val).2})) := by
      refine ⟨fun v x₂ _ hx₂ y₂ _ hy₂ ↦ ?_, fun x₂ _ y₂ _ hnf ↦ ?_⟩
      · simpa using hC.1 v.val (.inr x₂) trivial hx₂ (.inr y₂) trivial hy₂
      · obtain ⟨w, ⟨hx, hy⟩, huniq⟩ := hC.2 (.inr x₂) trivial (.inr y₂) trivial
          (by simpa using hnf)
        have hnt : ¬touches₁ w := fun ht ↦ hnot_both w ht x₂ y₂ ⟨hx, hy⟩
        refine ⟨⟨w, hnt⟩, ⟨hx, hy⟩, fun ⟨w', _⟩ ⟨hx', hy'⟩ ↦ ?_⟩
        exact Subtype.ext (huniq w' ⟨hx', hy'⟩)
    have hle₁ := hcov₁.partitionCoverNumber_le
    have hle₂ := hcov₂.partitionCoverNumber_le
    have hsum : Fintype.card κ₁ + Fintype.card κ₂ = r := by
      have hc := Fintype.card_subtype_compl touches₁
      have hle : Fintype.card κ₁ ≤ r := (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin r)
      simp only [Fintype.card_fin] at hc
      dsimp only [κ₁, κ₂] at hle ⊢
      rw [hc]
      omega
    calc onePartitionNumber f₁ + onePartitionNumber f₂
        ≤ Fintype.card κ₁ + Fintype.card κ₂ := add_le_add hle₁ hle₂
      _ = r := by exact_mod_cast hsum

/-- The `d × d` identity matrix `Id_d` has `1`-partition number `χ₁(Id_d) = d` (`main.tex:155`). -/
public theorem onePartitionNumber_identityMatrix (d : ℕ) :
    onePartitionNumber (identityMatrix d) = d := by
  apply le_antisymm
  · rw [onePartitionNumber_le_iff]
    refine ⟨fun i ↦ ({i}, {i}), isDisjointOnePartition_iff.mpr
      ⟨fun i x hx y hy ↦ ?_, fun i₁ i₂ x y hx₁ _ hx₂ _ ↦ ?_, fun x y hxy ↦ ?_⟩⟩
    · simp only [Set.mem_singleton_iff] at hx hy
      simp [hx, hy]
    · simp only [Set.mem_singleton_iff] at hx₁ hx₂
      exact hx₁.symm.trans hx₂
    · rw [identityMatrix_eq_true_iff] at hxy
      subst hxy
      exact ⟨x, rfl, rfl⟩
  · let diag : Fin d → Fin d × Fin d := fun i ↦ (i, i)
    have hdiag_inj : Function.Injective diag := fun _ _ h ↦ (Prod.mk.inj h).1
    let S : Finset (Fin d × Fin d) := Finset.univ.image diag
    have hS : IsFoolingSet (identityMatrix d) true S := by
      refine ⟨fun q hq ↦ ?_, fun q hq q' hq' h1 _ ↦ ?_⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
        simp [diag]
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq'
        simp only [diag, identityMatrix_eq_true_iff] at h1
        rw [h1]
    have hcov := Nondeterministic.card_le_coverNumberFun_of_isFoolingSet hS
      (A := Set.univ) (B := Set.univ) (fun _ _ ↦ ⟨trivial, trivial⟩)
    have hcard : S.card = d := by
      rw [Finset.card_image_of_injective _ hdiag_inj, Finset.card_univ, Fintype.card_fin]
    rw [hcard] at hcov
    exact hcov.trans Nondeterministic.coverNumberFun_le_partitionCoverNumberFun

end Papers.arxiv_2507_10426

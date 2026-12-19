import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

namespace P047

variable {V : Type} (G : SimpleGraph V)

def neighborColors {k : ℕ} (f : G.Coloring (Fin k)) (x : V) : Set (Fin k) :=
  f '' G.neighborSet x

def locating {k : ℕ} (f : G.Coloring (Fin k)) : Prop :=
  ∀ x y : V, x ≠ y → f x = f y → neighborColors G f x ≠ neighborColors G f y

noncomputable def chiNL : ℕ :=
  sInf {k : ℕ | ∃ f : G.Coloring (Fin k), locating G f}

noncomputable def vertexChange (v : V) : ℤ :=
  (chiNL (G.induce ({v}ᶜ : Set V)) : ℤ) - chiNL G

noncomputable def edgeChange (e : Sym2 V) : ℤ :=
  (chiNL (G.deleteEdges {e}) : ℤ) - chiNL G

def vertexChanges (n : ℕ) : Set ℤ :=
  {d | ∃ (H : SimpleGraph (Fin n)) (v : Fin n), vertexChange H v = d}

def edgeChanges (n : ℕ) : Set ℤ :=
  {d | ∃ (H : SimpleGraph (Fin n)) (e : Sym2 (Fin n)), e ∈ H.edgeSet ∧ edgeChange H e = d}

variable {G} {C : Type}

def sees (G : SimpleGraph V) (f : V → C) (x : V) (c : C) :=
  ∃ w, G.Adj x w ∧ f w = c

structure Good (G : SimpleGraph V) (f : V → C) : Prop where
  proper : ∀ {x y}, G.Adj x y → f x ≠ f y
  loc : ∀ x y, f x = f y → (∀ c, sees G f x c ↔ sees G f y c) → x = y

lemma transport {D : Type} {f : V → C} {g : V → D}
    (h : ∀ i j, g i = g j → f i = f j) {x y : V}
    (e : ∀ c, sees G g x c ↔ sees G g y c) :
    ∀ c, sees G f x c ↔ sees G f y c := by
  have aux : ∀ i j, (∀ c, sees G g i c ↔ sees G g j c) →
      ∀ c, sees G f i c → sees G f j c := by
    rintro i j a _ ⟨w, hw, rfl⟩
    obtain ⟨z,hz,ez⟩ := (a _).mp ⟨w,hw,rfl⟩
    exact ⟨z,hz,h _ _ ez⟩
  exact fun c => ⟨aux x y e c, aux y x (fun d => (e d).symm) c⟩

lemma Good.bound [Fintype C] {f : V → C} (h : Good G f) :
    chiNL G ≤ Fintype.card C := by
  let e := Fintype.equivFin C
  let g : G.Coloring (Fin (Fintype.card C)) :=
    SimpleGraph.Coloring.mk (e ∘ f) (fun a b => h.proper a (e.injective b))
  apply Nat.sInf_le
  refine ⟨g, ?_⟩
  intro x y n a b
  apply n
  apply h.loc x y (e.injective a)
  apply transport (g := ⇑g) (fun _ _ t => e.injective t)
  intro c
  exact Set.ext_iff.mp b c

lemma distinctGood (G : SimpleGraph V) : Good G id :=
  ⟨fun a => a.ne, fun _ _ h _ => h⟩

lemma optimal (G : SimpleGraph V) [Fintype V] :
    ∃ f : V → Fin (chiNL G), Good G f := by
  have hn : {k : ℕ | ∃ f : G.Coloring (Fin k), locating G f}.Nonempty := by
    let e := Fintype.equivFin V
    exact ⟨_, SimpleGraph.Coloring.mk e (fun a b => a.ne (e.injective b)),
      fun _ _ n a => (n (e.injective a)).elim⟩
  obtain ⟨f,h⟩ := Nat.sInf_mem hn
  exact ⟨f, f.valid, fun x y a b => by
    by_contra n
    exact h x y n a (Set.ext b)⟩

lemma emptyChi [Fintype V] (h : ∀ x y, ¬ G.Adj x y) :
    chiNL G = Fintype.card V := by
  obtain ⟨f,hf⟩ := optimal G
  refine le_antisymm (distinctGood G).bound ?_
  have inj : Function.Injective f := fun x y a =>
    hf.loc x y a (by simp [sees,h])
  simpa using Fintype.card_le_of_injective f inj

open scoped Classical

lemma remaining {n : ℕ} (v : Fin n) :
    Fintype.card ({v}ᶜ : Set (Fin n)) = n - 1 := by
  refine (Fintype.card_subtype_compl (fun x : Fin n => x = v)).trans ?_
  simp

lemma vertBounds {n : ℕ} (H : SimpleGraph (Fin n)) (v : Fin n) :
    -1 ≤ vertexChange H v ∧ 2 * vertexChange H v ≤ (n : ℤ) - 2 := by
  let S := ({v}ᶜ : Set (Fin n))
  let K := H.induce S
  have sz : Fintype.card S = n - 1 := remaining v
  have cap := (distinctGood K).bound
  rw [sz] at cap
  obtain ⟨f,h⟩ := optimal H
  let P := {p : Fin (chiNL H) × Bool // p ≠ (f v,true)}
  let g : S → P := fun x => ⟨(f x, decide (H.Adj x v)), by
    simp only [ne_eq, Prod.mk.injEq, decide_eq_true_eq]
    exact fun a => h.proper a.2 a.1⟩
  have proj : ∀ x y, g x = g y → f x = f y :=
    fun _ _ a => congrArg (fun p : P => p.val.1) a
  have hg : Good K g := by
    refine ⟨fun a b => h.proper a (proj _ _ b), ?_⟩
    intro x y a b
    have e := transport (f := fun z : S => f z) proj b
    have flag : H.Adj x v ↔ H.Adj y v := by
      have t := congrArg (fun p : P => p.val.2) a
      simpa [g] using t
    have split : ∀ (z : S) c, sees H f z c ↔
        sees K (fun w => f w) z c ∨ (H.Adj z v ∧ f v = c) := by
      intro z c
      constructor
      · rintro ⟨w,hw,ew⟩
        by_cases q : w = v
        · subst w; exact Or.inr ⟨hw,ew⟩
        exact Or.inl ⟨⟨w,q⟩,hw,ew⟩
      · rintro (⟨w,hw,ew⟩|⟨hw,ew⟩)
        · exact ⟨w,hw,ew⟩
        exact ⟨v,hw,ew⟩
    exact Subtype.ext (h.loc _ _ (proj _ _ a) (fun c => by rw [split,split,e,flag]))
  have count : Fintype.card P < chiNL H * 2 := by
    simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using (Fintype.card_subtype_lt (p := fun p : Fin (chiNL H) × Bool =>
      p ≠ (f v,true)) (x := (f v,true)) (by simp))
  have upper := hg.bound
  obtain ⟨u,hu⟩ := optimal K
  let r : Fin n → Option (Fin (chiNL K)) := fun x =>
    if a : x ∈ S then some (u ⟨x,a⟩) else none
  have rs (x : S) : r x = some (u x) := dite_eq_left x.property
  have rv : r v = none := dite_eq_right (by simp [S])
  have recover (x : S) (c) : sees H r x (some c) ↔ sees K u x c := by
    constructor
    · rintro ⟨w,hw,ew⟩
      by_cases q : w = v
      · subst w; simp [rv] at ew
      exact ⟨⟨w,q⟩,hw,Option.some.inj ((rs ⟨w,q⟩).symm.trans ew)⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w,hw,rs w⟩
  have hr : Good H r := by
    constructor
    · intro x y a b
      unfold r at b
      split at b <;> split at b <;> simp only [reduceCtorEq,Option.some.injEq] at b
      · exact hu.proper (show K.Adj ⟨x,by assumption⟩ ⟨y,by assumption⟩ from a) b
      · have := a.ne; simp [S] at *; grind
    · intro x y a b
      by_cases q : x ∈ S
      · by_cases t : y ∈ S
        · exact congrArg Subtype.val (hu.loc ⟨x,q⟩ ⟨y,t⟩
            (Option.some.inj ((rs ⟨x,q⟩).symm.trans (a.trans (rs ⟨y,t⟩))))
            (fun c => by rw [← recover, ← recover,b]))
        simp [r,q,t] at a
      by_cases t : y ∈ S
      · simp [r,q,t] at a
      simp [S] at q t
      exact q.trans t.symm
  have lower := hr.bound
  rw [Fintype.card_option,Fintype.card_fin] at lower
  change -1 ≤ (chiNL K : ℤ) - chiNL H ∧ 2 * ((chiNL K : ℤ) - chiNL H) ≤ _
  have := v.isLt
  omega

lemma starBound {n t : ℕ} (H : SimpleGraph (Fin n)) (ht : 1 ≤ t)
    (hn : t < n) (hs : n ≤ 2*t+2)
    (adj : ∀ x y, H.Adj x y ↔ (x.val = 0 ∧ 0 < y.val ∧ y.val ≤ t) ∨
      (y.val = 0 ∧ 0 < x.val ∧ x.val ≤ t)) : chiNL H ≤ t+1 := by
  let f : Fin n → Fin (t+1) := fun x =>
    ⟨if x.val ≤ t then x.val else x.val - (t+1), by split <;> omega⟩
  have active (x : Fin n) : (∃ c, sees H f x c) ↔ x.val ≤ t := by
    constructor
    · rintro ⟨_,w,a,_⟩
      rw [adj] at a
      omega
    intro a
    by_cases q : x.val = 0
    · let w : Fin n := ⟨1,by omega⟩
      exact ⟨_,w,(adj _ _).mpr (Or.inl ⟨q,by simp [w],ht⟩),rfl⟩
    let w : Fin n := ⟨0,by omega⟩
    exact ⟨_,w,(adj _ _).mpr (Or.inr ⟨rfl,by omega,a⟩),rfl⟩
  have good : Good H f := by
    constructor
    · intro x y a e
      rw [adj] at a
      have b := congrArg Fin.val e
      simp only [f] at b
      split_ifs at b <;> omega
    intro x y e b
    have q : x.val ≤ t ↔ y.val ≤ t := by rw [← active,← active]; exact exists_congr b
    have a := congrArg Fin.val e
    simp only [f] at a
    split_ifs at a <;> omega
  simpa using good.bound

lemma sharp (n : ℕ) (hn : 1 ≤ n) :
    IsGreatest (vertexChanges n) (if n ≤ 2 then -1 else ((n : ℤ)-2)/2) := by
  let v : Fin n := ⟨0,by omega⟩
  constructor
  · by_cases small : n ≤ 2
    · refine ⟨⊥,v,?_⟩
      unfold vertexChange
      rw [emptyChi (by simp),emptyChi (by simp),ite_eq_left small,remaining v]
      simp
      omega
    let t := (n-1)/2
    let H : SimpleGraph (Fin n) := {
      Adj := fun x y => (x.val = 0 ∧ 0 < y.val ∧ y.val ≤ t) ∨
        (y.val = 0 ∧ 0 < x.val ∧ x.val ≤ t)
      symm := ⟨fun _ _ a => a.symm⟩
      loopless := ⟨fun x a => by omega⟩ }
    refine ⟨H,v,?_⟩
    have cap := starBound (t := t) H (by omega) (by omega) (by omega) (fun _ _ => Iff.rfl)
    have b := (vertBounds H v).2
    have z : chiNL (H.induce ({v}ᶜ : Set (Fin n))) = n-1 := by
      rw [emptyChi]
      · exact remaining v
      intro x y
      have a : x.val ≠ v := x.property
      have d : y.val ≠ v := y.property
      change ¬ H.Adj x.val y.val
      simp only [H]
      have ax : x.val.val ≠ 0 := fun e => a (Fin.ext e)
      have dy : y.val.val ≠ 0 := fun e => d (Fin.ext e)
      omega
    unfold vertexChange at *
    rw [z] at b ⊢
    rw [ite_eq_right small]
    omega
  rintro _ ⟨H,w,rfl⟩
  have b := (vertBounds H w).2
  split
  · obtain ⟨f,h⟩ := optimal H
    have inj : Function.Injective f := by
      intro x y a
      by_cases eq : x = y
      · exact eq
      apply h.loc x y a
      have no (z : Fin n) : ¬ H.Adj x z := by
        intro e
        have en := e.ne
        have : y ≠ z := fun q => h.proper e (a.trans (congrArg f q))
        omega
      have no' (z : Fin n) : ¬ H.Adj y z := by
        intro e
        have en := e.ne
        have : x ≠ z := fun q => h.proper e (a.symm.trans (congrArg f q))
        omega
      simp [sees,no,no']
    have k := Fintype.card_le_of_injective f inj
    have r := (distinctGood (H.induce ({w}ᶜ : Set (Fin n)))).bound
    rw [remaining w] at r
    simp at k
    unfold vertexChange
    omega
  omega
lemma restore [Fintype V] (H K : SimpleGraph V) (x y : V)
    (del : ∀ i j, K.Adj i j ↔ H.Adj i j ∧ ¬ ((i=x ∧ j=y) ∨ (i=y ∧ j=x)))
    (f : V → Fin (chiNL K)) (h : Good K f)
    (choice : ∀ z, K.Adj x z → f z = f y → sees K f y (f x)) :
    chiNL H ≤ chiNL K + 1 := by
  let g := fun i => if i=x then none else some (f i)
  have proj : ∀ i j, g i = g j → f i = f j := by
    intro i j a
    unfold g at a
    split_ifs at a <;> simp_all only [Option.some.injEq]
  have hg : Good H g := by
    constructor
    · intro i j a b
      have e := proj _ _ b
      apply h.proper ((del i j).mpr ⟨a,?_⟩) e
      have := a.ne
      unfold g at b
      split_ifs at b <;> grind
    intro i j a b
    have e := proj _ _ a

    have aux : ∀ u v, g u = g v → f u = f v → (∀ c, sees H g u c ↔ sees H g v c) →
        ∀ c, sees K f u c → sees K f v c := by
      rintro u v gu eq r _ ⟨w,aw,rfl⟩
      by_cases same : u = v
      · subst v; exact ⟨w,aw,rfl⟩
      have aw' := (del _ _).mp aw
      obtain ⟨z,az,ez⟩ := (r _).mp ⟨w,aw'.1,rfl⟩
      have p := proj _ _ ez
      by_cases ok : K.Adj v z
      · exact ⟨z,ok,p⟩
      rw [del] at ok
      have cases' : (v=x ∧ z=y) ∨ (v=y ∧ z=x) := by tauto
      rcases cases' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simp [g,same] at gu
      have wx : w = z := by
        by_contra ne
        simp [g,ne] at ez
      subst w
      exact choice u aw.symm eq
    exact h.loc i j e (fun c => ⟨aux i j a e b c,aux j i a.symm e.symm (fun d => (b d).symm) c⟩)
  simpa using hg.bound

lemma edgeLimits {n : ℕ} (H : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    -1 ≤ edgeChange H e ∧ edgeChange H e ≤ 2 := by
  induction e using Sym2.ind
  rename_i x y
  let K := H.deleteEdges {s(x,y)}
  have d (i j) : K.Adj i j ↔ H.Adj i j ∧ ¬ ((i=x ∧ j=y) ∨ (i=y ∧ j=x)) := by
    simp [K,SimpleGraph.deleteEdges_adj,Sym2.eq_iff,and_comm,or_comm,and_left_comm]
  have lower : chiNL H ≤ chiNL K + 1 := by
    obtain ⟨f,h⟩ := optimal K
    by_cases a : sees K f y (f x)
    · exact restore H K x y d f h (fun _ _ _ => a)
    apply restore H K y x (fun i j => by rw [d,or_comm]) f h
    exact fun z az ez => (a ⟨z,az,ez⟩).elim
  obtain ⟨f,h⟩ := optimal H
  let g := fun i => if i=x then none else if i=y then some none else some (some (f i))
  have proj : ∀ i j, g i = g j → f i = f j := by
    intro i j a
    unfold g at a
    split_ifs at a <;> grind
  have hg : Good K g := by
    refine ⟨fun a b => h.proper ((d _ _).mp a).1 (proj _ _ b),?_⟩
    intro i j a b
    by_cases q : i=j
    · exact q
    have out : i ≠ x ∧ i ≠ y ∧ j ≠ x ∧ j ≠ y := by
      unfold g at a
      split_ifs at a <;> grind
    have eq := transport proj b
    apply h.loc i j (proj _ _ a)
    intro c
    simpa [sees,d,out.1,out.2.1,out.2.2.1,out.2.2.2] using eq c
  have upper := hg.bound
  simp only [Fintype.card_option,Fintype.card_fin] at upper
  change -1 ≤ (chiNL K : ℤ) - chiNL H ∧ (chiNL K : ℤ) - chiNL H ≤ 2
  omega
lemma edgeTwo {n : ℕ} (H : SimpleGraph (Fin n)) (x y : Fin n) (a : H.Adj x y)
    (b : chiNL H ≤ 2) : chiNL H = 2 := by
  obtain ⟨f,h⟩ := optimal H
  have := h.proper a
  omega

lemma single {n : ℕ} (x y : Fin n) (hx : x.val = 0) (hy : y.val = 1)
    (hn : n ≤ 4) :
    let H : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet {s(x,y)}
    s(x,y) ∈ H.edgeSet ∧ chiNL H = 2 ∧ chiNL (H.deleteEdges {s(x,y)}) = n := by
  intro H
  have a (i j) : H.Adj i j ↔ (i=x ∧ j=y) ∨ (i=y ∧ j=x) := by
    simp [H,SimpleGraph.fromEdgeSet_adj,Sym2.eq_iff]
    <;> grind
  have e := (a x y).mpr (Or.inl ⟨rfl,rfl⟩)
  refine ⟨e,edgeTwo H x y e ?_,?_⟩
  · apply starBound (t := 1) H (by omega) (by omega) (by omega)
    intro i j
    rw [a]
    omega
  rw [emptyChi]
  · simp
  intro i j
  simp [SimpleGraph.deleteEdges_adj,a,Sym2.eq_iff]
  <;> grind

lemma pathFacts :
    let H : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)}
    s(0,1) ∈ H.edgeSet ∧ chiNL H = 3 ∧ chiNL (H.deleteEdges {s(0,1)}) = 2 := by
  intro H
  let K := H.deleteEdges {s(0,1)}
  have a (i j) : H.Adj i j ↔ (i=1 ∧ j≠1) ∨ (j=1 ∧ i≠1) := by
    fin_cases i <;> fin_cases j <;> simp [H,SimpleGraph.fromEdgeSet_adj,Sym2.eq_iff]
  have d (i j) : K.Adj i j ↔ (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) := by
    fin_cases i <;> fin_cases j <;> simp [K,SimpleGraph.deleteEdges_adj,a,Sym2.eq_iff]
  refine ⟨(a 0 1).mpr (by decide),?_,?_⟩
  · obtain ⟨f,h⟩ := optimal H
    have inj : Function.Injective f := by
      intro i j e
      have na : ¬ H.Adj i j := fun t => h.proper t e
      rw [a] at na
      apply h.loc i j e
      intro c
      simp only [sees,a]
      grind
    have := Fintype.card_le_of_injective f inj
    have cap := (distinctGood H).bound
    simp at this cap
    omega
  apply edgeTwo K 1 2 ((d 1 2).mpr (by decide))
  let g : Fin 3 → Fin 2 := fun i => if i=1 then 1 else 0
  have h : Good K g := by
    constructor
    · intro i j t
      rw [d] at t
      rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    intro i j e r
    have b := r 1
    simp [sees,d,g] at b e
    grind
  simpa using h.bound


/-- Exact signed changes for both operations and the sharp vertex maximum at each order. -/
theorem main_theorem :
    (⋃ n, vertexChanges n) = Set.Ici (-1) ∧
    (⋃ n, edgeChanges n) = {-1, 0, 1, 2} ∧
    ∀ n : ℕ, 1 ≤ n → IsGreatest (vertexChanges n)
      (if n ≤ 2 then -1 else ((n : ℤ) - 2) / 2) := by
  refine ⟨?_,?_,sharp⟩
  · ext d
    simp only [Set.mem_iUnion,Set.mem_Ici]
    constructor
    · rintro ⟨n,H,v,rfl⟩
      exact (vertBounds H v).1
    intro h
    by_cases q : d = -1
    · subst d; exact ⟨1,(sharp 1 le_rfl).1⟩
    by_cases z : d = 0
    · subst d; exact ⟨3,(sharp 3 (by decide)).1⟩
    let n := 2*d.toNat+2
    have e : (if n ≤ 2 then (-1 : ℤ) else ((n : ℤ)-2)/2) = d := by
      split <;> omega
    exact ⟨n,e ▸ (sharp n (by omega)).1⟩
  ext d
  simp only [Set.mem_iUnion,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨n,H,e,_,rfl⟩
    have := edgeLimits H e
    omega
  rintro (rfl|rfl|rfl|rfl)
  · obtain ⟨a,b,c⟩ := pathFacts
    exact ⟨3,_,_,a,by rw [edgeChange,c,b]; decide⟩
  · obtain ⟨a,b,c⟩ := single (0 : Fin 2) 1 rfl rfl (by decide)
    exact ⟨2,_,_,a,by rw [edgeChange,c,b]; decide⟩
  · obtain ⟨a,b,c⟩ := single (0 : Fin 3) 1 rfl rfl (by decide)
    exact ⟨3,_,_,a,by rw [edgeChange,c,b]; decide⟩
  · obtain ⟨a,b,c⟩ := single (0 : Fin 4) 1 rfl rfl (by decide)
    exact ⟨4,_,_,a,by rw [edgeChange,c,b]; decide⟩

lemma validDeletions :
    ∃ (H : SimpleGraph (Fin 2)) (v w : Fin 2), s(v, w) ∈ H.edgeSet := by exact ⟨_,0,1,(single (0 : Fin 2) 1 rfl rfl (by decide)).1⟩

lemma singletonDeletion :
    chiNL (⊥ : SimpleGraph (Fin 1)) = 1 ∧
    chiNL ((⊥ : SimpleGraph (Fin 1)).induce ({0}ᶜ : Set (Fin 1))) = 0 := by
  constructor
  · rw [emptyChi (by simp)]; simp
  rw [emptyChi (by simp)]; simp

lemma oneEdgeTwoIsolates :
    let H : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1)}
    chiNL H = 2 ∧ chiNL (H.deleteEdges {s(0, 1)}) = 4 := by exact (single (0 : Fin 4) 1 rfl rfl (by decide)).2

lemma pathDeletion :
    let H : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)}
    chiNL H = 3 ∧ chiNL (H.deleteEdges {s(0, 1)}) = 2 := by exact pathFacts.2

end P047

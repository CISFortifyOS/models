module

public import Models.Process
public import Mathlib.Data.Set.Basic
public import Models.ProcessTable
public import Models.Utils

public import Mathlib.Data.Finset.Option
public import Mathlib.Logic.Relation

structure System where
  pt : ProcessTable
  root : ProcessId
  nextId : ProcessId

namespace System

@[simp] def createSystem : System :=
  let root : Process := Process.mk 0 ∅ none ∅
  System.mk (ProcessTable.addProcess ProcessTable.emptyTable root) root.pid 1

@[simp] def updateProcess (t : System) (p : Process) :=
  { t with pt := t.pt.addProcess p}

@[simp] def updateProcesses (t : System) (ps : List Process) :=
  List.foldl updateProcess t ps

def getLiveProcesses (p : System) : Finset ProcessId :=
  p.pt.keys

end System

namespace Process

@[simp] def spawn (parent : Process) (tree : System) : System :=
  let child := Process.mk tree.nextId ∅ (some parent.pid) ∅
  let parent := {parent with children := parent.children ∪ {tree.nextId}}
  let parent := {parent with handles := parent.handles ∪ {tree.nextId}}
  {tree.updateProcesses [child, parent] with nextId := tree.nextId + 1}

end Process

inductive Syscall where
| spawn
| exit

inductive Step : System -> Process -> Syscall -> System -> Prop
| spawn_ok (parent : Process) (tree : System)
    (hp : tree.pt.getProcess parent.pid = some parent) :
    Step tree parent Syscall.spawn (parent.spawn tree)

inductive Valid : System -> Prop
| empty (s : System) : s = System.createSystem → Valid s
| trans (s s' : System) (p : Process) (sc : Syscall) : Valid s → Step s p sc s' → Valid s'

def ValidCall (s : System) (p : Process) : Prop :=
  Valid s ∧ ProcessTable.Has s.pt p

inductive Child : System -> ProcessId -> ProcessId -> Prop
| child (s : System) (p : Process) (pid cpid : ProcessId) (hp : s.pt.getProcess pid = some p) (hc : cpid ∈ p.children): Child s pid cpid

def Descendant (pt : System) : ProcessId → ProcessId → Prop :=
  Relation.TransGen (Child pt)

theorem pid_get (pid : ProcessId) (p : Process) (s : System) (hs : Valid s) :
  s.pt.getProcess pid = some p → p.pid = pid := by
  intro h
  induction hs with
  | empty s' =>
    subst_vars
    simp only [ProcessTable.getProcess_eq] at h
    apply Finmap.lookup_some at h
    rw [ProcessTable.emptyTable_eq] at h
    rw [Finmap.lookup_empty] at h
    simp only [reduceCtorEq, or_false] at h
    lia
  | trans pt pt' p' s ht hs ih =>
    cases hs with
    | spawn_ok parent tree hp =>
      simp at h
      apply Finmap.lookup_some at h
      cases h with
      | inl h => lia
      | inr h =>
        apply Finmap.lookup_some at h
        cases h with
        | inl h => lia
        | inr h => apply ih at h; assumption

theorem pid_unique (x y : Process) (s : System)
  (hx : ProcessTable.Has s.pt x) (hy : ProcessTable.Has s.pt y)
    (heq : x.pid = y.pid) :
  x = y := by
  rw [ProcessTable.Has] at hx hy
  rw [heq] at hx
  rw [hx] at hy
  injections

theorem getProcess_eq_some_iff_mem (p : Process) (s : System) (h : Valid s) (hp : ProcessTable.Has s.pt p):
  p.pid ∈ s.pt ↔ s.pt.getProcess p.pid = some p := by
  constructor
  · intro hmem
    rw [ProcessTable.getProcess]
    induction h with
    | empty s' =>
      subst_vars
      rw [System.createSystem, ProcessTable.emptyTable] at hmem ⊢
      dsimp only at hmem ⊢
      rw [ProcessTable.mem_addProcess] at hmem
      cases hmem with (try contradiction)
      | inl h =>
        dsimp only at h
        rw [h]
        rw [ProcessTable.addProcess]
        dsimp only
        rw [Finmap.lookup_insert]
        let p' : Process := { pid := 0, children := ∅, parent := none, handles := ∅ }
        have h' : p'.pid = 0 := by lia
        have heq : p.pid = p'.pid := by lia
        have h' : ProcessTable.Has System.createSystem.pt p' := by
          simp only [ProcessTable.Has, System.createSystem, ProcessTable.emptyTable_eq]
          simp only [ProcessTable.addProcess_eq, ProcessTable.getProcess_eq]
          rw [@Finmap.lookup_insert]
        have hpp : p = p' := by
          exact pid_unique _ _ _ hp h' heq
        subst hpp
        congr
    | trans s s' p' sc hs hstep ih =>
      cases hstep with
      | spawn_ok parent tree hparent =>
        simp only [ProcessTable.getProcess_eq, Process.spawn, System.updateProcesses,
          Finset.union_singleton, List.foldl_cons, System.updateProcess, ProcessTable.addProcess_eq,
          List.foldl_nil, Finmap.mem_insert] at *
        rwa [ProcessTable.Has, ProcessTable.getProcess_eq] at hp
  · intro hpid
    rw [← ProcessTable.getProcess_isSome_iff, hpid]
    simp

theorem process_not_own_child (t : System) (pid : ProcessId)
  (ht : Valid t) (hp : pid ∈ t.pt)
  : ¬ Child t pid pid := by
  intro h
  induction ht with
  | empty =>
    subst_vars
    rw [System.createSystem] at h
    dsimp only at h
    rw [ProcessTable.emptyTable_eq, ProcessTable.addProcess_eq] at h
    dsimp only at h
    cases h with
    | child p pid cpid hp hc =>
      dsimp only at hp
      rw [ProcessTable.getProcess] at hp
      apply Finmap.lookup_some at hp
      cases hp with (try contradiction)
      | inl h =>
        obtain ⟨hpid, hp⟩ := h
        subst_vars
        contradiction
  | trans pt pt' p s ht hs ih =>
    apply ih
    · cases hs with
      | spawn_ok parent tree =>
        rw [Process.spawn] at hp h
        dsimp only [System.updateProcesses, System.updateProcess, List.foldl_cons, List.foldl_nil, ProcessTable.addProcess_eq] at hp h
        repeat rw [Finmap.mem_insert] at hp
        cases h with
        | child p' pid cpid hp' hc' =>
          dsimp only [ProcessTable.getProcess_eq] at hp'
          apply Finmap.lookup_some at hp'
          cases hp' with
          | inl h =>
            obtain ⟨hpid, hp⟩ := h
            subst_vars
            dsimp only at hc'
            sorry
          | inr h => sorry
    · cases hs with
      | spawn_ok parent tree =>
        rw [Process.spawn] at h
        dsimp only at h
        cases h with
        | child p' pid cpid hp hc =>
          simp only [System.updateProcesses, System.updateProcess,
            List.foldl_cons, List.foldl_nil, ProcessTable.addProcess_eq,
            ProcessTable.getProcess] at hp
          apply Finmap.lookup_some at hp
          cases hp with
          | inl h =>
            obtain ⟨hpid, hp⟩ := h
            subst hpid
            apply Child.child _ p'
            · sorry
            · assumption
          | inr h =>
            apply Finmap.lookup_some at h
            cases h with
            | inl h =>
              obtain ⟨hpid, hp⟩ := h
              subst hpid
              apply Child.child _ p'
              · sorry
              · assumption
            | inr h =>
              apply Child.child _ p'
              · rwa [ProcessTable.getProcess]
              · assumption


theorem process_tree_acyclic (t : System) (pid : ProcessId) (ht : Valid t) :
  ¬ Descendant t pid pid := by
  sorry

def indeg (pid : ProcessId) (t : System) : Nat :=
  (t.getLiveProcesses.filter
    (fun p => (t.pt.getProcess p).any
      (fun proc => decide (pid ∈ proc.children))))
  |> Finset.card

theorem process_tree_indeg (t : System) (ht : Valid t) :
  ∀ (pid : ProcessId), pid ∈ t.getLiveProcesses → if t.root = pid then indeg pid t = 0 else indeg pid t = 1 := by
  sorry

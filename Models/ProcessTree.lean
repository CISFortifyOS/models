module

public import Models.Process
public import Mathlib.Data.Set.Basic
public import Models.ProcessTable

public import Mathlib.Data.Finset.Option

structure ProcessTree where
  pt : ProcessTable
  root : ProcessId
  nextId : ProcessId

namespace ProcessTree

def createProcessTree : ProcessTree :=
  let root : Process := Process.mk 0 ∅ none ∅
  ProcessTree.mk (ProcessTable.addProcess ProcessTable.emptyTable root) root.pid 1

def updateProcess (t : ProcessTree) (p : Process) :=
  { t with pt := t.pt.addProcess p}

def updateProcesses (t : ProcessTree) (ps : List Process) :=
  List.foldl updateProcess t ps

def getLiveProcesses (p : ProcessTree) : Finset ProcessId :=
  p.pt.keys

end ProcessTree

namespace Process

def spawn (parent : Process) (tree : ProcessTree) : ProcessTree :=
  let child := Process.mk tree.nextId ∅ (some parent.pid) ∅
  let parent := {parent with children := parent.children ∪ {tree.nextId}}
  let parent := {parent with handles := parent.handles ∪ {tree.nextId}}
  {tree.updateProcesses [child, parent] with nextId := tree.nextId + 1}

end Process

inductive Syscall where
| spawn
| exit

inductive Step : ProcessTree -> Process -> Syscall -> ProcessTree -> Prop
| spawn_ok (parent : Process) (tree : ProcessTree) : Step tree parent Syscall.spawn (parent.spawn tree)

inductive Multistep : ProcessTree -> ProcessTree -> Prop
| refl {pt : ProcessTree} : Multistep pt pt
| trans (pt pt' pt'' : ProcessTree) (p : Process) (s : Syscall) : Step pt p s pt' → Multistep pt' pt'' → Multistep pt pt''

def ValidTree (pt : ProcessTree) : Prop :=
  Multistep ProcessTree.createProcessTree pt

inductive Descendant : ProcessTree -> ProcessId -> ProcessId -> Prop
| child (pt : ProcessTree) (p : Process) (pid cpid : ProcessId) (hp : pt.pt.getProcess pid = some p) (hc : cpid ∈ p.children): Descendant pt pid cpid
| trans (pt : ProcessTree) (x y z : ProcessId) : Descendant pt x y → Descendant pt y z → Descendant pt x z

theorem process_tree_acyclic (t : ProcessTree) (pid : ProcessId) (ht : ValidTree t):
  ¬ Descendant t pid pid := by
  intro contra
  cases ht with
  | refl =>
    cases contra with
    | child p pid cpid heq hc =>
      rw [ProcessTree.createProcessTree] at heq
      dsimp only at heq
      rw [ProcessTable.emptyTable_eq, ProcessTable.getProcess_addProcess] at heq
      dsimp only at heq
      rw [ProcessTable.getProcess, Finmap.lookup_empty] at heq
      rw [Option.ite_none_right_eq_some] at heq
      obtain ⟨hpid, hp⟩ := heq
      injections hp
      subst_vars
      contradiction
    | trans x y z hxy hyz =>
      induction hxy with
      | child p pid cpid hp hc =>
        rw [ProcessTree.createProcessTree] at hp
        dsimp only at hp
        rw [ProcessTable.emptyTable_eq, ProcessTable.getProcess_addProcess] at hp
        dsimp only at hp
        rw [ProcessTable.getProcess, Finmap.lookup_empty] at hp
        rw [Option.ite_none_right_eq_some] at hp
        obtain ⟨_, hp⟩ := hp
        injections hp
        subst hp
        dsimp at hc
        contradiction
      | trans x y z h _ _ ih =>
        exact ih (Descendant.trans _ _ _ _ hyz h)
  | trans pt pt' _ p s hs ih => sorry

def indeg (pid : ProcessId) (t : ProcessTree) : Nat :=
  (t.getLiveProcesses.filter
    (fun p => (t.pt.getProcess p).any
      (fun proc => decide (pid ∈ proc.children))))
  |> Finset.card

theorem process_tree_indeg (t : ProcessTree) (ht : ValidTree t) :
  ∀ (pid : ProcessId), pid ∈ t.getLiveProcesses → if t.root = pid then indeg pid t = 0 else indeg pid t = 1 := by
  intro pid hin
  by_cases h : t.root = pid
  · rw [h, ite_eq_left rfl]
    cases ht with
    | refl =>
      rw [ProcessTree.createProcessTree, indeg]
      simp
      intro x hmem
      rw [ProcessTree.getLiveProcesses] at hmem
      dsimp only at hmem
      rw [Finmap.mem_keys, ProcessTable.emptyTable_eq] at hmem
      rw [ProcessTable.addProcess_eq, Finmap.mem_insert] at hmem
      dsimp only at hmem
      cases hmem with
      | inr h => cases h
      | inl h =>
        subst h
        rw [ProcessTable.getProcess_addProcess]
        dsimp
        rfl
    | trans pt' pt'' p s _ _ ih => sorry
  · rw [ite_eq_right h]
    cases ht with
    | refl =>
      exfalso
      apply h
      sorry
    | trans pt' pt'' p s _ _ ih => sorry

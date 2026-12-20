theory RingWave
  imports "FLP.Multiset"
          "IsaNet.Event_Systems"
begin

type_synonym node = nat (* идентификатор узла *)

datatype local_state = 
  Unvisited             (* еще не получил фишку *)
  | WaitingForToken     (* отправил и ждет возвращения *)
  | TokenForwarded      (* отправил *)
  | Decided             (* получил и принял решение *)

datatype direction = 
  Clockwise             (* движение по часовой стрелке *)
  | Counterclockwise    (* движение против часовой *)

datatype ring_type =    (* тип кольца одно-/двунаправленное *)
  Unidirectional
  | Bidirectional

datatype token = Token  (* передаваемая фишка *)

datatype ('p, 'v) wave_message = 
  StartSignal 'p
  | Message 'p 'p 'v

definition init_states :: "node \<Rightarrow> local_state" where
  "init_states p = Unvisited"

record ('p, 'v, 's) configuration = 
  states :: "'p \<Rightarrow> 's"
  msgs :: "('p, 'v) wave_message multiset"

type_synonym message = "(node, token) wave_message"
type_synonym config = "(node, token, local_state) configuration"

(* инициатор - узел с идентификатором 0 *)
(* определяем соседа по направлению движения *)

definition nodes :: "nat \<Rightarrow> node set" where
  "nodes n = {0..<n}"

definition next_node :: "nat \<Rightarrow> node \<Rightarrow> node" where
  "next_node n p = (p + 1) mod n"
definition prev_node :: "nat \<Rightarrow> node \<Rightarrow> node" where
  "prev_node n p = (p + n - 1) mod n"

definition initiator :: node where
  "initiator = 0"

(* формальная модель волнового алгоритма
   для двунаправленного кольца из n узлов. 
   требуем, чтобы n \<ge> 3 *)

locale ring_wave =
  fixes n :: nat
  fixes topology :: ring_type
  assumes valid_size: "n \<ge> 3"
begin

definition position :: "direction \<Rightarrow> nat \<Rightarrow> node" where
  "position d k = (
    if d = Clockwise then k mod n
    else (n - (k mod n)) mod n)"

(* недетерминированное отношение локальных переходов,
   определяющее новое состояние процесса и отправляемые сообщения *)

inductive wave_trans :: "node \<Rightarrow> local_state \<Rightarrow> message \<Rightarrow> local_state \<Rightarrow> message multiset \<Rightarrow> bool" where
  Start:
  "\<lbrakk> p = initiator; 
    s = Unvisited; 
    q = next_node n p \<or> 
    (topology = Bidirectional \<and> q = prev_node n p) 
   \<rbrakk> \<Longrightarrow> wave_trans p s (StartSignal p) WaitingForToken {# Message p q Token}"
  | Forward:
  "\<lbrakk> p \<noteq> initiator; 
    s = Unvisited; 
    (q = prev_node n p \<and> p' = next_node n p) \<or>
    (topology = Bidirectional \<and> q = next_node n p \<and> p' = prev_node n p)
   \<rbrakk> \<Longrightarrow> wave_trans p s (Message q p Token) TokenForwarded {# Message p p' Token}"
  | Finish:
  "\<lbrakk> p = initiator; 
    s = WaitingForToken; 
    q = prev_node n p \<or>
    (topology = Bidirectional \<and> q = next_node n p) 
   \<rbrakk> \<Longrightarrow> wave_trans p s (Message q p Token) Decided (\<lambda>x. 0)"


(* 1. начальная конфигурация волнового алгоритма
   2. его конфигурация от запуска до обработки
      фишки после возврашения к инициатору
   3. конечная конфигурация *)

definition initial_config :: "config" where
  "initial_config =
    \<lparr> states = init_states,
    msgs = {# StartSignal initiator } \<rparr>"

definition wave_config :: "direction \<Rightarrow> nat \<Rightarrow> config" where
  "wave_config d k =
    \<lparr> states = (\<lambda>p.
      if p = initiator then WaitingForToken
      else if (if d = Clockwise then 1 \<le> p \<and> p < k else n - k < p \<and> p < n)
      then TokenForwarded
      else Unvisited),
    msgs = {# Message (position d (k - 1)) (position d k) Token } \<rparr>"

definition final_config :: "config" where
  "final_config =
    \<lparr> states = (\<lambda>p.
      if p = initiator then Decided
      else if p \<in> nodes n then TokenForwarded
      else Unvisited),
    msgs = (\<lambda>x. 0) \<rparr>"

(* отношение глобальных переходов системы *)

inductive wave_step :: "config \<Rightarrow> message \<Rightarrow> config \<Rightarrow> bool" where

  ExternalStep:
    "\<lbrakk> msgs c (StartSignal p) > 0;
    wave_trans p (states c p) (StartSignal p) s' M \<rbrakk>
      \<Longrightarrow> wave_step c (StartSignal p)
    (c\<lparr> states := (states c)(p := s'),
    msgs := (\<lambda>x. msgs c x - (if x = StartSignal p then 1 else 0) + M x) \<rparr>)"

  | InternalStep:
    "\<lbrakk> msgs c (Message q p t) > 0;
    wave_trans p (states c p) (Message q p t) s' M \<rbrakk>
      \<Longrightarrow> wave_step c (Message q p t)
    (c\<lparr> states := (states c)(p := s'),
    msgs := (\<lambda>x. msgs c x - (if x = Message q p t then 1 else 0) + M x) \<rparr>)"

(* далее будем использовать библиотеку IsaNet, которая 
   поддерживает недетерминированные переходы. для этого
   задаем событийную систему, чтобы использовать Event_Systems *)

definition wave_ES :: "(message, config) ES" where
  "wave_ES = \<lparr> init = (\<lambda>c. c = initial_config), trans = wave_step \<rparr>"

(* лемма 1. 
   пусть C0 = initial_config, Ci = wave_config(i).
   докажем, что после обработки сигнала запуска 
   возможен переход из состояния C0 в состояние C1 *)

lemma WaveStartStepExists:
  assumes "d = Clockwise \<or> topology = Bidirectional"
  shows "wave_step initial_config (StartSignal initiator) (wave_config d 1)"
proof -
  have start:
    "wave_trans initiator Unvisited (StartSignal initiator)
      WaitingForToken {# Message initiator (position d 1) Token }"
    apply (rule wave_trans.Start)
    unfolding position_def initiator_def next_node_def prev_node_def
    apply (cases d)
    using assms valid_size
    apply simp_all
    by blast

  show ?thesis
    unfolding wave_step.simps
    apply (rule disjI1)
    apply (rule exI[where x = initial_config])
    apply (rule exI[where x = initiator])
    apply (rule exI[where x = WaitingForToken])
    apply (rule exI[where x = "{# Message initiator (position d 1) Token }"])
    using start valid_size
    unfolding initial_config_def wave_config_def
      init_states_def initiator_def position_def
    by (cases d) (auto simp: fun_eq_iff)
qed

(* лемма 2. 
   докажем, что любой узел 1 \<le> k < n может
   обработать фишку и передать ее узлу k + 1 
   (возможен переход из состояния Ck в 
   состояние Ck+1) *)

lemma WaveForwardStepExists:
  assumes "1 \<le> k" and "k < n"
  assumes "d = Clockwise \<or> topology = Bidirectional"
  shows "wave_step (wave_config d k) (Message (position d (k - 1)) (position d k) Token) (wave_config d (k + 1))"
proof -

(* вспомогательные утверждения *)

(* утв 1. 
   вычисление следующего узла при 
   движении против часовой 
*)

  have ccw_next:
    "(n - Suc k mod n) mod n = (n + n - Suc k) mod n"
  proof (cases "Suc k = n")
    case True
    then show ?thesis by simp
  next
    case False
    have "Suc k mod n = Suc k"
      using assms False by simp
    moreover have "n + n - Suc k = (n - Suc k) + n"
      using assms(2) by arith
    ultimately show ?thesis by simp
  qed

(* утв 2. 
   вычисление предыдущего узла при 
   движении по часовой 
*)

  have cw_prev:
    "k - Suc 0 = (k + n - Suc 0) mod n"
  proof -
    have sum_eq:
      "k + n - Suc 0 = (k - Suc 0) + n"
      using assms by arith
    have bound:
      "k - Suc 0 < n"
      using assms by arith
    show ?thesis
      unfolding sum_eq
      using bound by simp
  qed

(* утв 3. 
   вычисление предыдущего узла при 
   движении против часовой 
*)

  have ccw_prev:
    "(Suc n - k) mod n = Suc (n - k) mod n"
  proof -
    have "Suc n - k = Suc (n - k)"
      using assms by arith
    then show ?thesis by simp
  qed

(* ------------------------------------- *)

  show ?thesis
    using assms valid_size
    unfolding wave_step.simps wave_trans.simps
    unfolding wave_config_def position_def
      initiator_def next_node_def prev_node_def
    apply (cases d)
    apply simp_all
    apply (simp_all add: fun_eq_iff ccw_next)
    apply (rule exI[where x = "Suc k mod n"])
    using cw_prev
    apply simp
    using ccw_prev
    apply (subgoal_tac "n - Suc k < n - k")
    apply simp
    apply (rule conjI)
    apply arith
    apply (rule exI[where x = "(n + n - Suc k) mod n"])
    by simp_all
qed

(* лемма 3. 
   докажем, что после возвращения фишки к
   инициатору система может перейти из
   состояния Cn в состояние C' = final_config *)

lemma WaveFinishStepExists:
  assumes "d = Clockwise \<or> topology = Bidirectional"
  shows "wave_step (wave_config d n) (Message (position d (n - 1)) initiator Token) final_config"
  using assms valid_size
  unfolding wave_step.simps wave_trans.simps
  unfolding wave_config_def final_config_def
    position_def initiator_def nodes_def
    next_node_def prev_node_def
  by (cases d) (auto simp: fun_eq_iff)

(* лемма 4. 
   докажем, что все промежуточные конфигурации 
   достижимы *)

lemma WaveConfigReachable:
  assumes "1 \<le> k" and "k \<le> n"
  assumes "d = Clockwise \<or> topology = Bidirectional"
  shows "reach wave_ES (wave_config d k)"

  using assms
proof (induction k)
  case 0
  then show ?case by simp
next
  case (Suc k)
  show ?case
  proof (cases "k = 0")
    case True

    have "reach wave_ES (wave_config d 1)"
    proof (rule reach.reach_trans)
      show "trans wave_ES initial_config
        (StartSignal initiator) (wave_config d 1)"
        using WaveStartStepExists assms(3)
        by (simp add: wave_ES_def)

      show "reach wave_ES initial_config"
        by (rule reach.reach_init)
           (simp add: wave_ES_def)
    qed
    then show ?thesis using True by simp
  next
    case False
    then have reach_i:
      "reach wave_ES (wave_config d k)"
      using Suc False by simp

    have forward_step:
      "trans wave_ES (wave_config d k)
        (Message (position d (k - 1)) (position d k) Token)
        (wave_config d (Suc k))"
      using Suc False WaveForwardStepExists
      by (auto simp: wave_ES_def)

    show ?thesis
      using forward_step reach_i
      by (rule reach.reach_trans)
  qed
qed

(* теорема.
   из начальной конфигурации C0 можно 
   добраться до конечной конфигурации  С'.
   то есть волновой алгоритм выполняется
   корректно  *)

theorem WaveCompletion:
  shows "reach wave_ES final_config"
proof -
  have reach_n:
    "reach wave_ES (wave_config Clockwise n)"
    using WaveConfigReachable valid_size by simp

  have last_step:
    "trans wave_ES (wave_config Clockwise n)
      (Message (position Clockwise (n - 1)) initiator Token)
      final_config"
    using WaveFinishStepExists
    by (simp add: wave_ES_def)

  show ?thesis
    using last_step reach_n
    by (rule reach.reach_trans)
qed


(* волновым алгоритмом называется распределенный алгоритм,
   каждая с.п. которого удовлетворяет следующим пунктам: *)

(* 1. завершаемость. все вычисления конечны. *)

(* лемма 5. 
   переход из начальной конфигурации по сообщению
   m в конфигурацию c возможен тогда и только тогда,
   когда m является сигналом запуска, адресованным
   инициатору, и существует направление d, для которого
   c = wave_config d 1. *)

lemma WaveStartStep:
  shows "wave_step initial_config m c \<longleftrightarrow>
    (\<exists>d. (d = Clockwise \<or> topology = Bidirectional) \<and> m = StartSignal initiator \<and> c = wave_config d 1)"
proof (rule iffI)
  assume "wave_step initial_config m c"
  then show "\<exists>d. (d = Clockwise \<or> topology = Bidirectional) \<and>
    m = StartSignal initiator \<and> c = wave_config d 1"
    using valid_size
    unfolding wave_step.simps wave_trans.simps
    unfolding initial_config_def wave_config_def
      position_def init_states_def initiator_def
      next_node_def prev_node_def
    apply (auto simp: fun_eq_iff)
    apply (rule exI[where x = Counterclockwise])
    apply simp
    apply presburger
    done
next
  assume "\<exists>d. (d = Clockwise \<or> topology = Bidirectional) \<and>
    m = StartSignal initiator \<and> c = wave_config d 1"
  then show "wave_step initial_config m c"
    using WaveStartStepExists
    by blast
qed

(* лемма 6. 
   при 1 \<le> k < n переход из конфигурации wave_config d k
   по сообщению m в конфигурацию c возможен тогда и только
   тогда, когда m является фишкой направления d, адресованной узлу 
   position d k, и c = wave_config d (k + 1). *)

lemma WaveForwardStep:
  assumes "1 \<le> k" and "k < n"
  assumes "d = Clockwise \<or> topology = Bidirectional"
  shows "wave_step (wave_config d k) m c \<longleftrightarrow> 
      (m = Message (position d (k - 1)) (position d k) Token \<and> c = wave_config d (k + 1))"
proof (rule iffI)
  assume step: "wave_step (wave_config d k) m c"

(* вспомогательные утверждения *)

(* утв 1.
   определение единственного доступного сообщения 
*)

  have get_message:
    "m = Message (position d (k - 1)) (position d k) Token"
    using step
    unfolding wave_step.simps wave_config_def
    by (auto split: if_splits)

(* утв 2.
   индекс следующего узла против часовой через prev_node
*)

  have ccw_neighbor:
    "(n + n - Suc k) mod n = n - Suc k"
  proof -
    have sum_eq:
      "n + n - Suc k = (n - Suc k) + n"
      using assms by arith
    have bound:
      "n - Suc k < n"
      using assms valid_size by arith
    show ?thesis
      unfolding sum_eq
      using bound by simp
  qed

(* утв 3.
   индекс следующего узла против часовой через position
*)

  have ccw_position:
    "(n - Suc k mod n) mod n = n - Suc k"
  proof (cases "Suc k = n")
    case True
    then show ?thesis by simp
  next
    case False
    have "Suc k < n"
      using assms False by arith
    then show ?thesis by simp
  qed

(* утв 4.
   соседи одного узла не совпадают
*)

  have neighbors_neq:
    "(Suc n - k) mod n \<noteq> n - Suc k"
  proof (cases "k = 1")
    case True
    then show ?thesis using valid_size by simp
  next
    case False
    have "Suc n - k < n"
      using assms False by arith
    then have "(Suc n - k) mod n = Suc n - k"
      by simp
    then show ?thesis using assms by arith
  qed

(* утв 5.
   определение конфигурации после 
   передачи фишки следующему узлу
*)

  have get_config:
    "c = wave_config d (k + 1)"
    using step get_message assms valid_size
    unfolding wave_step.simps wave_trans.simps
      wave_config_def position_def initiator_def
      next_node_def prev_node_def
    apply (cases d)
    apply (simp_all split: if_splits)
    apply (elim exE conjE disjE)+
    apply (simp_all add: fun_eq_iff)
    apply (cases "Suc k = n")
    apply simp_all
    apply (elim exE conjE disjE)+
    apply (simp_all add: fun_eq_iff)
    apply (simp_all only: ccw_neighbor ccw_position)
    apply (metis neighbors_neq)
    apply (rule conjI)
    apply arith
    by simp

(* ------------------------------------- *)

  show
    "m = Message (position d (k - 1)) (position d k) Token \<and>
     c = wave_config d (k + 1)"
    using get_message get_config by simp
next
  assume
    "m = Message (position d (k - 1)) (position d k) Token \<and>
     c = wave_config d (k + 1)"
  then show "wave_step (wave_config d k) m c"
    using assms WaveForwardStepExists
    by blast
qed


(* лемма 7. 
   переход из конфигурации wave_config d n
   по сообщению m в конфигурацию c возможен тогда
   и только тогда, когда m является фишкой
   направления d, адресованной инициатору,
   и c = final_config. *)

lemma WaveFinishStep:
  assumes "d = Clockwise \<or> topology = Bidirectional"
  shows "wave_step (wave_config d n) m c \<longleftrightarrow>
    (m = Message (position d (n - 1)) initiator Token \<and> c = final_config)"

proof (rule iffI)
  assume "wave_step (wave_config d n) m c"
  then show
    "m = Message (position d (n - 1)) initiator Token \<and>
     c = final_config"
    using assms valid_size
    unfolding wave_step.simps wave_trans.simps
    unfolding wave_config_def final_config_def
      position_def initiator_def nodes_def
      next_node_def prev_node_def
    apply (cases d)
    apply simp_all
    apply (elim exE conjE disjE)+
    apply (simp_all split: if_splits)
    apply (simp_all add: fun_eq_iff)
    done
next
  assume
    "m = Message (position d (n - 1)) initiator Token \<and>
     c = final_config"
  then show "wave_step (wave_config d n) m c"
    using assms WaveFinishStepExists
    by blast
qed

(* лемма 8. 
   из конечной конфигурации невозможно выполнить
   переход ни по одному сообщению m ни в какую 
   конфигурацию c. *)

lemma WaveFinalNoStep:
  shows "\<not> wave_step final_config m c"
  unfolding wave_step.simps final_config_def
  by simp

(* теорема о завершаемости *)

theorem WaveTermination:
  shows "\<not> (\<exists>f :: nat \<Rightarrow> config.
    f 0 = initial_config \<and> (\<forall>i. \<exists>m. wave_step (f i) m (f (Suc i))))"
proof
  assume "\<exists>f :: nat \<Rightarrow> config.
    f 0 = initial_config \<and> (\<forall>i. \<exists>m. wave_step (f i) m (f (Suc i)))"

  then obtain f where
    initial: "f 0 = initial_config" and
    steps: "\<forall>i. \<exists>m. wave_step (f i) m (f (Suc i))"
    by blast

  have start_step: "\<exists>m. wave_step initial_config m (f 1)"
    using steps initial by (metis One_nat_def)

  then obtain d where
    first: "f 1 = wave_config d 1" and
    valid_direction: "d = Clockwise \<or> topology = Bidirectional"
    using WaveStartStep by blast

  have forward_step:
    "1 \<le> k \<Longrightarrow> k \<le> n \<Longrightarrow> f k = wave_config d k" for k
  proof (induction k)
    case 0
    then show ?case by simp
  next
    case (Suc k)
    show ?case
    proof (cases "k = 0")
      case True
      then show ?thesis
        using first by simp
    next
      case False

      have bounds: "1 \<le> k" "k < n"
        using Suc.prems False by simp_all

      have "\<exists>m. wave_step (wave_config d k) m (f (Suc k))"
        using steps Suc.IH bounds by (simp; metis)

      then show ?thesis
        using WaveForwardStep[OF bounds valid_direction]
        by auto
    qed
  qed

  have last_step: "f n = wave_config d n"
    using forward_step valid_size by simp

  have "\<exists>m. wave_step (wave_config d n) m (f (Suc n))"
    using steps last_step by metis

  then have final: "f (Suc n) = final_config"
    using WaveFinishStep[OF valid_direction] by blast

  have "\<exists>m. wave_step final_config m (f (Suc (Suc n)))"
    using steps final by metis

  then show False
    using WaveFinalNoStep by blast
qed

(* 2. принятие решения. в каждом вычислении действие
      принятия решения выполняется хотя бы раз. *)

theorem WaveDecision:
  assumes reachable: "reach wave_ES c"
  assumes terminal: "\<forall>m c'. \<not> wave_step c m c'"
  shows "states c initiator = Decided"
proof -
  have configs:
    "c = initial_config \<or> (\<exists>d k. 1 \<le> k \<and> k \<le> n \<and> (d = Clockwise \<or> topology = Bidirectional) \<and> c = wave_config d k) \<or> c = final_config"

    using reachable
    apply (induction rule: reach.induct)
    apply (simp add: wave_ES_def)

    apply (simp only: wave_ES_def ES.select_convs)
    apply (elim disjE)

    apply (simp add: WaveStartStep)
    using valid_size
    apply fastforce

    apply (elim exE conjE)
    apply (case_tac "k = n")
    apply (simp add: WaveFinishStep)
    apply (frule le_neq_implies_less, assumption)

    apply (simp add: WaveForwardStep)
    apply (rule disjI2)
    apply (rule disjI1)
    apply (rule_tac x = d in exI)
    apply (rule_tac x = "Suc k" in exI)
    apply simp

    apply (simp add: WaveFinalNoStep)
    done

  from configs show ?thesis
    apply (elim disjE)
    using terminal WaveStartStepExists[where d = Clockwise]
    apply blast

    apply (elim exE conjE)
    apply (case_tac "k = n")

    using terminal WaveFinishStepExists
    apply blast

    apply (frule le_neq_implies_less, assumption)
    using terminal WaveForwardStepExists
    apply blast

    apply (simp add: final_config_def)
    done
qed


(* 3. полнота покрытия. действие принятия решения 
      является следствием хотя бы одного действия 
      в каждом узле. *)

(* theorem WaveCoverage: ... *)


end

end
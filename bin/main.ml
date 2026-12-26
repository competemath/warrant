let usage () =
  prerr_endline
    "usage: warrant [--report PATH] [--allow-axioms PATH] [--progress N] [FILE]\n\
    \  (reads a lean4export NDJSON file; standard input when no FILE or '-')";
  exit 64

let load_allowed_axioms path =
  let j =
    try Yojson.Safe.from_file path
    with Sys_error m | Yojson.Json_error m ->
      prerr_endline ("bad --allow-axioms file: " ^ m);
      exit 64
  in
  match j with
  | `List xs ->
      List.map
        (function
          | `String s -> s
          | _ ->
              prerr_endline "bad --allow-axioms file: expected a JSON list of axiom names";
              exit 64)
        xs
  | _ ->
      prerr_endline "bad --allow-axioms file: expected a JSON list of axiom names";
      exit 64

let parse_args argv =
  let report = ref None in
  let allow_axioms = ref None in
  let progress = ref 0 in
  let file = ref None in
  let rec go = function
    | [] -> ()
    | "--report" :: p :: rest ->
        report := Some p;
        go rest
    | "--allow-axioms" :: p :: rest ->
        allow_axioms := Some p;
        go rest
    | "--progress" :: n :: rest ->
        (match int_of_string_opt n with Some k when k > 0 -> progress := k | _ -> usage ());
        go rest
    | s :: _ when String.length s > 1 && s.[0] = '-' -> usage ()
    | f :: rest ->
        if !file <> None then usage ();
        file := Some f;
        go rest
  in
  go (List.tl (Array.to_list argv));
  (!report, !allow_axioms, !progress, !file)

let () =
  Gc.set { (Gc.get ()) with Gc.space_overhead = 400; minor_heap_size = 8_388_608 };
  let report_path, allow_axioms_path, progress_every, file = parse_args Sys.argv in
  let allowed = Option.map load_allowed_axioms allow_axioms_path in
  let ic =
    match file with
    | None | Some "-" -> stdin
    | Some f -> (
        try open_in_bin f
        with Sys_error m ->
          prerr_endline m;
          exit 64)
  in
  let decls = ref 0 in
  let on_decl n =
    decls := n;
    if progress_every > 0 && n mod progress_every = 0 then
      Printf.eprintf "progress: %d declarations\n%!" n
  in
  let constants_admitted = ref 0 in
  let axioms_declared = ref [] in
  let on_env env =
    constants_admitted := Warrant.Env.size env;
    axioms_declared := List.map Warrant.Name.to_string (Warrant.Env.axioms env)
  in
  match Warrant.Check.run ~on_decl ~on_env ic with
  | Warrant.Check.Accept ->
      (match allowed with
      | Some permitted -> (
          match List.find_opt (fun a -> not (List.mem a permitted)) !axioms_declared with
          | Some bad ->
              prerr_endline ("rejected: unpermitted axiom " ^ bad);
              exit 1
          | None -> ())
      | None -> ());
      (match report_path with
      | Some p ->
          let j =
            `Assoc
              [
                ("verdict", `String "accepted");
                ("declarations_checked", `Int !decls);
                ("constants_admitted", `Int !constants_admitted);
                ("axioms_declared", `List (List.map (fun s -> `String s) !axioms_declared));
              ]
          in
          let oc = open_out_bin p in
          output_string oc (Yojson.Safe.pretty_to_string j ^ "\n");
          close_out oc
      | None -> ());
      print_endline "accepted";
      exit 0
  | Warrant.Check.Rejected m ->
      prerr_endline ("rejected: " ^ m);
      exit 1
  | Warrant.Check.Declined m ->
      prerr_endline ("declined: " ^ m);
      exit 2

require 'digest'
require 'fileutils'
require 'tempfile'
Dir.chdir(__dir__)
mode,target = ARGV
abort "expected check or fetch" unless %w[check fetch].include?(mode)
selected = File.readlines("third-party.tsv").drop(1).map {|s| s.chomp.split("\t")}.select do |path,*rest|
  !target || path.start_with?(target+"/") ||
    (%w[b m fi23-ly-co1-hn].include?(target) && path=="data/CompleteDatabase")
end
abort "No inputs selected" if selected.empty?
selected.each do |path,bytes,sha,url,source|
  abort "Invalid path" unless path.match?(%r{\A[a-zA-Z0-9_./-]+\z}) && !path.start_with?("/") && !path.split("/").include?("..")
  abort "Invalid digest" unless sha.match?(/\A[0-9a-f]{64}\z/)
  abort "Invalid URL" unless url.start_with?("https://brauer.maths.qmul.ac.uk/Atlas/spor/","https://www.math.rwth-aachen.de/~Ines.Hoehler/Data/NewDatabase/")
  valid = ->(name) {File.size(name)==Integer(bytes) && Digest::SHA256.file(name).hexdigest==sha}
  if File.exist?(path)
    abort "Existing input differs: #{path}" unless valid.call(path)
  elsif mode=="check"
    abort "Missing #{path}. Run sh fetch.sh or supply it from a matching local copy." 
  else
    dir=File.dirname(path)
    FileUtils.mkdir_p(dir)
    Tempfile.create("input-",dir) do |f|
      f.close
      puts "Fetching #{path}"
      # The ATLAS primary server (named in the AtlasRep catalogue) offers HTTP only; its mirror is second.
      # The length and SHA-256 digest decide whether a file is accepted, whichever server sent it.
      primary=url.sub("https://brauer.maths.qmul.ac.uk/Atlas/","http://atlas.math.rwth-aachen.de/Atlas/")
      ok=[primary,url].uniq.any? do |from|
        system("curl","--proto","=http,https","--proto-redir","=http,https","-fLsS","--retry","2","--connect-timeout","30","--max-time","300","-o",f.path,from) && valid.call(f.path)
      end
      abort "Download failed, or wrong size or SHA-256: #{path}" unless ok
      File.link(f.path,path)
    end
  end
end
puts "Verified #{selected.length} external inputs"
